// Media Sieve v2.0.0 — Pure JS MPEG-TS & fMP4 Muxer
((globalObj) => {
  "use strict";

  const TS_PACKET_SIZE = 188;
  const TS_SYNC_BYTE = 0x47;
  const TS_STREAM_TYPE_MP3_1 = 0x03;
  const TS_STREAM_TYPE_MP3_2 = 0x04;
  const TS_STREAM_TYPE_AAC_ADTS = 0x0f;
  const TS_STREAM_TYPE_H264 = 0x1b;

  const ADTS_SAMPLE_RATES = [
    96000, 88200, 64000, 48000, 44100, 32000, 24000, 22050,
    16000, 12000, 11025, 8000, 7350
  ];

  const ISO_TOP_BOX_TYPES = new Set([
    "ftyp",
    "styp",
    "moov",
    "moof",
    "sidx",
    "mdat",
    "free",
    "skip",
    "emsg",
    "prft"
  ]);

  const HIGH_PROFILES = new Set([100, 110, 122, 244, 44, 83, 86, 118, 128, 138, 139, 134]);

  function toUint8Array(input) {
    if (!input) return new Uint8Array(0);
    if (input instanceof Uint8Array) return input;
    if (input instanceof ArrayBuffer) return new Uint8Array(input);
    if (ArrayBuffer.isView(input)) {
      return new Uint8Array(input.buffer, input.byteOffset, input.byteLength);
    }
    return new Uint8Array(0);
  }

  function concatUint8Arrays(arrays) {
    let total = 0;
    for (let i = 0; i < arrays.length; i += 1) {
      if (arrays[i]) total += arrays[i].byteLength;
    }
    const out = new Uint8Array(total);
    let offset = 0;
    for (let i = 0; i < arrays.length; i += 1) {
      const part = arrays[i];
      if (!part || part.byteLength === 0) continue;
      out.set(part, offset);
      offset += part.byteLength;
    }
    return out;
  }

  function readUint16BE(buf, off) {
    return ((buf[off] << 8) | buf[off + 1]) >>> 0;
  }

  function readInt16BE(buf, off) {
    const u = ((buf[off] << 8) | buf[off + 1]) >>> 0;
    return u >= 0x8000 ? u - 0x10000 : u;
  }

  function readUint32BE(buf, off) {
    return (
      ((buf[off] << 24) | (buf[off + 1] << 16) | (buf[off + 2] << 8) | buf[off + 3]) >>>
      0
    );
  }

  function readInt32BE(buf, off) {
    return (buf[off] << 24) | (buf[off + 1] << 16) | (buf[off + 2] << 8) | buf[off + 3];
  }

  function readUint64BE(buf, off) {
    const hi = readUint32BE(buf, off);
    const lo = readUint32BE(buf, off + 4);
    return hi * 0x100000000 + lo;
  }

  function readInt64BE(buf, off) {
    const hi = readInt32BE(buf, off);
    const lo = readUint32BE(buf, off + 4);
    return hi * 0x100000000 + lo;
  }

  function writeUint16BE(buf, off, val) {
    buf[off] = (val >>> 8) & 0xff;
    buf[off + 1] = val & 0xff;
  }

  function writeInt16BE(buf, off, val) {
    buf[off] = (val >> 8) & 0xff;
    buf[off + 1] = val & 0xff;
  }

  function writeUint32BE(buf, off, val) {
    buf[off] = (val >>> 24) & 0xff;
    buf[off + 1] = (val >>> 16) & 0xff;
    buf[off + 2] = (val >>> 8) & 0xff;
    buf[off + 3] = val & 0xff;
  }

  function writeInt32BE(buf, off, val) {
    buf[off] = (val >> 24) & 0xff;
    buf[off + 1] = (val >> 16) & 0xff;
    buf[off + 2] = (val >> 8) & 0xff;
    buf[off + 3] = val & 0xff;
  }

  function writeUint64BE(buf, off, val) {
    const safeVal = Math.max(0, Math.floor(Number(val) || 0));
    const hi = Math.floor(safeVal / 0x100000000);
    const lo = safeVal >>> 0;
    writeUint32BE(buf, off, hi >>> 0);
    writeUint32BE(buf, off + 4, lo);
  }

  function writeInt64BE(buf, off, val) {
    const b = BigInt(Math.trunc(Number(val) || 0));
    const u = b < 0n ? (1n << 64n) + b : b;
    writeUint32BE(buf, off, Number((u >> 32n) & 0xffffffffn));
    writeUint32BE(buf, off + 4, Number(u & 0xffffffffn));
  }

  function asciiBytes(str) {
    const out = new Uint8Array(str.length);
    for (let i = 0; i < str.length; i += 1) {
      out[i] = str.charCodeAt(i) & 0xff;
    }
    return out;
  }

  function readAscii(buf, off, len) {
    let s = "";
    for (let i = 0; i < len; i += 1) {
      s += String.fromCharCode(buf[off + i]);
    }
    return s;
  }

  function makeBox(type, ...parts) {
    let payloadLen = 0;
    for (let i = 0; i < parts.length; i += 1) {
      if (parts[i]) payloadLen += parts[i].byteLength;
    }
    const out = new Uint8Array(8 + payloadLen);
    writeUint32BE(out, 0, out.byteLength);
    for (let i = 0; i < 4; i += 1) {
      out[4 + i] = type.charCodeAt(i) & 0xff;
    }
    let offset = 8;
    for (let i = 0; i < parts.length; i += 1) {
      const p = parts[i];
      if (!p || p.byteLength === 0) continue;
      out.set(p, offset);
      offset += p.byteLength;
    }
    return out;
  }

  function makeFullBox(type, version, flags, ...parts) {
    const vf = new Uint8Array(4);
    vf[0] = version & 0xff;
    vf[1] = (flags >>> 16) & 0xff;
    vf[2] = (flags >>> 8) & 0xff;
    vf[3] = flags & 0xff;
    return makeBox(type, vf, ...parts);
  }

  function isMpegTs(rawBytes) {
    const bytes = toUint8Array(rawBytes);
    if (bytes.byteLength < TS_PACKET_SIZE) {
      return false;
    }
    if (bytes[0] === TS_SYNC_BYTE) {
      let checks = 0;
      for (let off = 0; off + TS_PACKET_SIZE <= bytes.byteLength && checks < 4; off += TS_PACKET_SIZE) {
        if (bytes[off] !== TS_SYNC_BYTE) return false;
        checks += 1;
      }
      return checks >= 1;
    }
    // Check small leading offset up to 188 bytes
    for (let shift = 1; shift < TS_PACKET_SIZE && shift + TS_PACKET_SIZE * 2 <= bytes.byteLength; shift += 1) {
      if (bytes[shift] === TS_SYNC_BYTE && bytes[shift + TS_PACKET_SIZE] === TS_SYNC_BYTE) {
        return true;
      }
    }
    return false;
  }

  function isIsoBmff(rawBytes) {
    const bytes = toUint8Array(rawBytes);
    if (bytes.byteLength < 8) return false;
    const size = readUint32BE(bytes, 0);
    if (size < 8 && size !== 0) return false;
    const boxType = readAscii(bytes, 4, 4);
    return ISO_TOP_BOX_TYPES.has(boxType);
  }

  function parseIsoBoxes(rawBytes, start = 0, end = null) {
    const bytes = toUint8Array(rawBytes);
    const limit = end == null ? bytes.byteLength : Math.min(bytes.byteLength, end);
    const boxes = [];
    let pos = Math.max(0, start);

    while (pos + 8 <= limit) {
      const size32 = readUint32BE(bytes, pos);
      const type = readAscii(bytes, pos + 4, 4);
      let headerSize = 8;
      let boxEnd = 0;

      if (size32 === 1) {
        if (pos + 16 > limit) break;
        const hi = readUint32BE(bytes, pos + 8);
        const lo = readUint32BE(bytes, pos + 12);
        const size64 = hi * 0x100000000 + lo;
        headerSize = 16;
        boxEnd = pos + size64;
      } else if (size32 === 0) {
        boxEnd = limit;
      } else {
        boxEnd = pos + size32;
      }

      if (boxEnd < pos + headerSize || boxEnd > limit) {
        break;
      }

      boxes.push({
        type,
        offset: pos,
        size: boxEnd - pos,
        headerSize,
        dataOffset: pos + headerSize,
        dataEnd: boxEnd,
        data: bytes.subarray(pos + headerSize, boxEnd),
        raw: bytes.subarray(pos, boxEnd)
      });
      pos = boxEnd;
    }

    return boxes;
  }

  function findBox(boxes, type) {
    for (let i = 0; i < boxes.length; i += 1) {
      if (boxes[i].type === type) return boxes[i];
    }
    return null;
  }

  function findBoxes(boxes, type) {
    const res = [];
    for (let i = 0; i < boxes.length; i += 1) {
      if (boxes[i].type === type) res.push(boxes[i]);
    }
    return res;
  }

  // --- SPS Exp-Golomb Dimension Parser ---
  function stripEmulationPrevention(nalu) {
    const out = [];
    for (let i = 0; i < nalu.byteLength; i += 1) {
      if (i >= 2 && nalu[i] === 0x03 && nalu[i - 1] === 0x00 && nalu[i - 2] === 0x00) {
        continue;
      }
      out.push(nalu[i]);
    }
    return new Uint8Array(out);
  }

  function createBitReader(bytes) {
    let bytePos = 0;
    let bitPos = 0;
    function readBit() {
      if (bytePos >= bytes.byteLength) {
        throw new Error("Unexpected end of SPS");
      }
      const bit = (bytes[bytePos] >> (7 - bitPos)) & 1;
      bitPos += 1;
      if (bitPos === 8) {
        bitPos = 0;
        bytePos += 1;
      }
      return bit;
    }
    function readBits(n) {
      let val = 0;
      for (let i = 0; i < n; i += 1) {
        val = (val << 1) | readBit();
      }
      return val >>> 0;
    }
    function readUE() {
      let zeros = 0;
      while (readBit() === 0) {
        zeros += 1;
        if (zeros > 31) throw new Error("Exp-Golomb overflow");
      }
      if (zeros === 0) return 0;
      return ((1 << zeros) - 1 + readBits(zeros)) >>> 0;
    }
    function readSE() {
      const code = readUE();
      const sign = code & 1 ? 1 : -1;
      return sign * Math.ceil(code / 2);
    }
    return { readBit, readBits, readUE, readSE };
  }

  function parseSpsDimensions(spsNalu) {
    try {
      const rbsp = stripEmulationPrevention(spsNalu);
      if (rbsp.byteLength < 5) {
        return { width: 1280, height: 720 };
      }
      const br = createBitReader(rbsp.subarray(1));
      const profileIdc = br.readBits(8);
      br.readBits(8); // constraint flags
      br.readBits(8); // level_idc
      br.readUE(); // seq_parameter_set_id

      let chromaFormatIdc = 1;
      if (HIGH_PROFILES.has(profileIdc)) {
        chromaFormatIdc = br.readUE();
        if (chromaFormatIdc === 3) {
          br.readBit(); // separate_colour_plane_flag
        }
        br.readUE(); // bit_depth_luma_minus8
        br.readUE(); // bit_depth_chroma_minus8
        br.readBit(); // qpprime_y_zero_transform_bypass_flag
        const seqScalingMatrixPresent = br.readBit();
        if (seqScalingMatrixPresent) {
          const count = chromaFormatIdc !== 3 ? 8 : 12;
          for (let i = 0; i < count; i += 1) {
            if (br.readBit()) {
              const sizeOfScalingList = i < 6 ? 16 : 64;
              let lastScale = 8;
              let nextScale = 8;
              for (let j = 0; j < sizeOfScalingList; j += 1) {
                if (nextScale !== 0) {
                  const delta = br.readSE();
                  nextScale = (lastScale + delta + 256) % 256;
                }
                lastScale = nextScale === 0 ? lastScale : nextScale;
              }
            }
          }
        }
      }

      br.readUE(); // log2_max_frame_num_minus4
      const picOrderCntType = br.readUE();
      if (picOrderCntType === 0) {
        br.readUE();
      } else if (picOrderCntType === 1) {
        br.readBit();
        br.readSE();
        br.readSE();
        const numRefFramesInCycle = br.readUE();
        for (let i = 0; i < numRefFramesInCycle; i += 1) {
          br.readSE();
        }
      }

      br.readUE(); // max_num_ref_frames
      br.readBit(); // gaps_in_frame_num_value_allowed_flag
      const picWidthInMbsMinus1 = br.readUE();
      const picHeightInMapUnitsMinus1 = br.readUE();
      const frameMbsOnlyFlag = br.readBit();
      if (!frameMbsOnlyFlag) {
        br.readBit();
      }
      br.readBit(); // direct_8x8_inference_flag

      let cropLeft = 0;
      let cropRight = 0;
      let cropTop = 0;
      let cropBottom = 0;
      if (br.readBit()) {
        cropLeft = br.readUE();
        cropRight = br.readUE();
        cropTop = br.readUE();
        cropBottom = br.readUE();
      }

      const cropUnitX = chromaFormatIdc === 0 ? 1 : chromaFormatIdc === 3 ? 1 : 2;
      const cropUnitY =
        (chromaFormatIdc === 0 ? 1 : chromaFormatIdc === 1 ? 2 : 1) * (2 - frameMbsOnlyFlag);

      const width = (picWidthInMbsMinus1 + 1) * 16 - (cropLeft + cropRight) * cropUnitX;
      const height =
        (2 - frameMbsOnlyFlag) * (picHeightInMapUnitsMinus1 + 1) * 16 -
        (cropTop + cropBottom) * cropUnitY;

      if (width > 0 && width <= 16384 && height > 0 && height <= 16384) {
        return { width, height };
      }
    } catch (_) {
      // Fallback for synthetic/minimal SPS headers
    }
    return { width: 1280, height: 720 };
  }

  // --- Annex-B & ADTS Parsers ---
  function extractAnnexBNalus(buf) {
    const nalus = [];
    let i = 0;
    let start = -1;
    const len = buf.byteLength;

    while (i < len) {
      let scLen = 0;
      if (i + 3 < len && buf[i] === 0x00 && buf[i + 1] === 0x00 && buf[i + 2] === 0x00 && buf[i + 3] === 0x01) {
        scLen = 4;
      } else if (i + 2 < len && buf[i] === 0x00 && buf[i + 1] === 0x00 && buf[i + 2] === 0x01) {
        scLen = 3;
      }
      if (scLen > 0) {
        if (start >= 0 && i > start) {
          nalus.push(buf.subarray(start, i));
        }
        i += scLen;
        start = i;
      } else {
        i += 1;
      }
    }

    if (start >= 0 && len > start) {
      nalus.push(buf.subarray(start, len));
    }
    return nalus;
  }

  function parseAdtsFrames(buf) {
    const frames = [];
    let pos = 0;
    const len = buf.byteLength;

    while (pos + 7 <= len) {
      if (buf[pos] === 0xff && (buf[pos + 1] & 0xf0) === 0xf0) {
        const protectionAbsent = buf[pos + 1] & 0x01;
        const headerSize = protectionAbsent ? 7 : 9;
        const profile = (buf[pos + 2] >> 6) & 0x03;
        const freqIndex = (buf[pos + 2] >> 2) & 0x0f;
        const channelConfig = ((buf[pos + 2] & 0x01) << 2) | ((buf[pos + 3] >> 6) & 0x03);
        const frameLength =
          ((buf[pos + 3] & 0x03) << 11) |
          (buf[pos + 4] << 3) |
          ((buf[pos + 5] >> 5) & 0x07);

        if (frameLength >= headerSize && pos + frameLength <= len) {
          const sampleRate = ADTS_SAMPLE_RATES[freqIndex] || 44100;
          frames.push({
            audioObjectType: profile + 1,
            freqIndex,
            sampleRate,
            channelConfig: channelConfig || 2,
            data: buf.subarray(pos + headerSize, pos + frameLength),
            rawFrame: buf.subarray(pos, pos + frameLength)
          });
          pos += frameLength;
          continue;
        }
      }
      pos += 1;
    }

    return frames;
  }

  function parseTimestamp33(buf, off) {
    const b0 = (buf[off] >> 1) & 0x07;
    const b1 = buf[off + 1];
    const b2 = (buf[off + 2] >> 1) & 0x7f;
    const b3 = buf[off + 3];
    const b4 = (buf[off + 4] >> 1) & 0x7f;
    return b0 * 1073741824 + b1 * 4194304 + b2 * 32768 + b3 * 128 + b4;
  }

  function parsePesHeader(pes) {
    if (pes.byteLength < 9 || pes[0] !== 0x00 || pes[1] !== 0x00 || pes[2] !== 0x01) {
      return null;
    }
    const streamId = pes[3];
    const ptsDtsFlags = (pes[7] >> 6) & 0x03;
    const headerDataLen = pes[8];
    const payloadOffset = 9 + headerDataLen;
    if (payloadOffset > pes.byteLength) {
      return null;
    }
    let pts = null;
    let dts = null;
    if ((ptsDtsFlags === 2 || ptsDtsFlags === 3) && pes.byteLength >= 14) {
      pts = parseTimestamp33(pes, 9);
      dts = pts;
    }
    if (ptsDtsFlags === 3 && pes.byteLength >= 19) {
      dts = parseTimestamp33(pes, 14);
    }
    return {
      streamId,
      pts,
      dts,
      payload: pes.subarray(payloadOffset)
    };
  }

  // --- ISO BMFF Init & Fragment Builders ---
  function buildAvcCBox(sps, pps) {
    const profileIdc = sps.byteLength > 1 ? sps[1] : 0x42;
    const compat = sps.byteLength > 2 ? sps[2] : 0xe0;
    const levelIdc = sps.byteLength > 3 ? sps[3] : 0x1e;
    const payload = new Uint8Array(11 + sps.byteLength + pps.byteLength);
    let pos = 0;
    payload[pos++] = 1; // configurationVersion
    payload[pos++] = profileIdc;
    payload[pos++] = compat;
    payload[pos++] = levelIdc;
    payload[pos++] = 0xff; // 4-byte NALU length prefix
    payload[pos++] = 0xe1; // 1 SPS
    writeUint16BE(payload, pos, sps.byteLength);
    pos += 2;
    payload.set(sps, pos);
    pos += sps.byteLength;
    payload[pos++] = 1; // 1 PPS
    writeUint16BE(payload, pos, pps.byteLength);
    pos += 2;
    payload.set(pps, pos);
    return makeBox("avcC", payload);
  }

  function buildEsdsBox(audioObjectType, freqIndex, channelConfig) {
    const asc0 = ((audioObjectType & 0x1f) << 3) | ((freqIndex >> 1) & 0x07);
    const asc1 = ((freqIndex & 0x01) << 7) | ((channelConfig & 0x0f) << 3);
    const data = new Uint8Array([
      // ES_Descriptor (tag 0x03, size 25)
      0x03, 0x19, 0x00, 0x01, 0x00,
      // DecoderConfigDescriptor (tag 0x04, size 17)
      0x04, 0x11, 0x40, 0x15, 0x00, 0x00, 0x00,
      0x00, 0x01, 0xf4, 0x00, // maxBitrate
      0x00, 0x01, 0xf4, 0x00, // avgBitrate
      // DecoderSpecificInfo (tag 0x05, size 2)
      0x05, 0x02, asc0 & 0xff, asc1 & 0xff,
      // SLConfigDescriptor (tag 0x06, size 1, predefined=2)
      0x06, 0x01, 0x02
    ]);
    return makeFullBox("esds", 0, 0, data);
  }

  function buildMatrix() {
    const m = new Uint8Array(36);
    writeUint32BE(m, 0, 0x00010000);
    writeUint32BE(m, 16, 0x00010000);
    writeUint32BE(m, 32, 0x40000000);
    return m;
  }

  function buildMvhdBox(timescale, nextTrackId) {
    const buf = new Uint8Array(96);
    writeUint32BE(buf, 8, timescale);
    writeUint32BE(buf, 12, 0); // duration
    writeUint32BE(buf, 16, 0x00010000); // rate 1.0
    writeUint16BE(buf, 20, 0x0100); // volume 1.0
    buf.set(buildMatrix(), 32);
    writeUint32BE(buf, 92, nextTrackId);
    return makeFullBox("mvhd", 0, 0, buf);
  }

  function buildTkhdBox(trackId, width, height, isAudio) {
    const buf = new Uint8Array(80);
    writeUint32BE(buf, 8, trackId);
    writeUint16BE(buf, 32, isAudio ? 0x0100 : 0); // volume
    buf.set(buildMatrix(), 36);
    writeUint32BE(buf, 72, isAudio ? 0 : ((width & 0xffff) << 16) >>> 0);
    writeUint32BE(buf, 76, isAudio ? 0 : ((height & 0xffff) << 16) >>> 0);
    return makeFullBox("tkhd", 0, 0x000007, buf);
  }

  function buildMdhdBox(timescale) {
    const buf = new Uint8Array(20);
    writeUint32BE(buf, 8, timescale);
    writeUint32BE(buf, 12, 0);
    writeUint16BE(buf, 16, 0x55c4); // "und"
    return makeFullBox("mdhd", 0, 0, buf);
  }

  function buildHdlrBox(handlerType, name) {
    const nameBytes = asciiBytes(name + "\0");
    const buf = new Uint8Array(20 + nameBytes.byteLength);
    buf.set(asciiBytes(handlerType), 4);
    buf.set(nameBytes, 20);
    return makeFullBox("hdlr", 0, 0, buf);
  }

  function buildDinfBox() {
    const urlBox = makeFullBox("url ", 0, 1);
    const drefHeader = new Uint8Array(4);
    writeUint32BE(drefHeader, 0, 1);
    return makeBox("dinf", makeFullBox("dref", 0, 0, drefHeader, urlBox));
  }

  function buildEmptySampleTable(stsdBox) {
    const zero4 = new Uint8Array(4);
    const zero8 = new Uint8Array(8);
    return makeBox(
      "stbl",
      stsdBox,
      makeFullBox("stts", 0, 0, zero4),
      makeFullBox("stsc", 0, 0, zero4),
      makeFullBox("stsz", 0, 0, zero8),
      makeFullBox("stco", 0, 0, zero4)
    );
  }

  function buildVideoTrak(trackId, videoMeta) {
    const width = videoMeta.width || 1280;
    const height = videoMeta.height || 720;
    const avcC = buildAvcCBox(videoMeta.sps, videoMeta.pps);

    const avc1Header = new Uint8Array(78);
    writeUint16BE(avc1Header, 6, 1); // data_reference_index
    writeUint16BE(avc1Header, 24, width);
    writeUint16BE(avc1Header, 26, height);
    writeUint32BE(avc1Header, 28, 0x00480000);
    writeUint32BE(avc1Header, 32, 0x00480000);
    writeUint16BE(avc1Header, 40, 1); // frame_count
    writeUint16BE(avc1Header, 74, 0x0018); // depth
    writeUint16BE(avc1Header, 76, 0xffff); // pre_defined

    const avc1Box = makeBox("avc1", avc1Header, avcC);
    const entryCount = new Uint8Array(4);
    writeUint32BE(entryCount, 0, 1);
    const stsd = makeFullBox("stsd", 0, 0, entryCount, avc1Box);

    const vmhd = makeFullBox("vmhd", 0, 1, new Uint8Array(8));
    const minf = makeBox("minf", vmhd, buildDinfBox(), buildEmptySampleTable(stsd));
    const mdia = makeBox(
      "mdia",
      buildMdhdBox(90000),
      buildHdlrBox("vide", "VideoHandler"),
      minf
    );
    return makeBox("trak", buildTkhdBox(trackId, width, height, false), mdia);
  }

  function buildAudioTrak(trackId, audioMeta) {
    const sampleRate = audioMeta.sampleRate || 44100;
    const channels = audioMeta.channelConfig || 2;
    const esds = buildEsdsBox(
      audioMeta.audioObjectType || 2,
      audioMeta.freqIndex != null ? audioMeta.freqIndex : 4,
      channels
    );

    const mp4aHeader = new Uint8Array(28);
    writeUint16BE(mp4aHeader, 6, 1); // data_reference_index
    writeUint16BE(mp4aHeader, 16, channels);
    writeUint16BE(mp4aHeader, 18, 16); // sampleSize
    writeUint32BE(mp4aHeader, 24, ((sampleRate & 0xffff) << 16) >>> 0);

    const mp4aBox = makeBox("mp4a", mp4aHeader, esds);
    const entryCount = new Uint8Array(4);
    writeUint32BE(entryCount, 0, 1);
    const stsd = makeFullBox("stsd", 0, 0, entryCount, mp4aBox);

    const smhd = makeFullBox("smhd", 0, 0, new Uint8Array(4));
    const minf = makeBox("minf", smhd, buildDinfBox(), buildEmptySampleTable(stsd));
    const mdia = makeBox(
      "mdia",
      buildMdhdBox(sampleRate),
      buildHdlrBox("soun", "SoundHandler"),
      minf
    );
    return makeBox("trak", buildTkhdBox(trackId, 0, 0, true), mdia);
  }

  function buildTrexBox(trackId) {
    const buf = new Uint8Array(20);
    writeUint32BE(buf, 0, trackId);
    writeUint32BE(buf, 4, 1); // default_sample_description_index
    return makeFullBox("trex", 0, 0, buf);
  }

  function buildInitSegment(videoTrackId, videoMeta, audioTrackId, audioMeta) {
    const ftyp = makeBox(
      "ftyp",
      asciiBytes("isom"),
      new Uint8Array([0, 0, 2, 0]),
      asciiBytes("isom"),
      asciiBytes("iso6"),
      asciiBytes("avc1"),
      asciiBytes("mp41")
    );
    const traks = [];
    const trexs = [];
    let maxTrackId = 0;

    if (videoMeta && videoMeta.sps && videoMeta.pps) {
      traks.push(buildVideoTrak(videoTrackId, videoMeta));
      trexs.push(buildTrexBox(videoTrackId));
      maxTrackId = Math.max(maxTrackId, videoTrackId);
    }
    if (audioMeta) {
      traks.push(buildAudioTrak(audioTrackId, audioMeta));
      trexs.push(buildTrexBox(audioTrackId));
      maxTrackId = Math.max(maxTrackId, audioTrackId);
    }

    const mvex = makeBox("mvex", ...trexs);
    const moov = makeBox("moov", buildMvhdBox(90000, maxTrackId + 1), ...traks, mvex);
    return concatUint8Arrays([ftyp, moov]);
  }

  function buildFragment(trackId, sequenceNumber, baseDecodeTime, samples, isVideo) {
    if (!samples || samples.length === 0) return null;

    const mfhdPayload = new Uint8Array(4);
    writeUint32BE(mfhdPayload, 0, sequenceNumber);
    const mfhd = makeFullBox("mfhd", 0, 0, mfhdPayload);

    const tfhdPayload = new Uint8Array(4);
    writeUint32BE(tfhdPayload, 0, trackId);
    const tfhd = makeFullBox("tfhd", 0, 0x020000, tfhdPayload); // default-base-is-moof

    const tfdtPayload = new Uint8Array(8);
    writeUint64BE(tfdtPayload, 0, baseDecodeTime);
    const tfdt = makeFullBox("tfdt", 1, 0, tfdtPayload);

    const trunFlags = isVideo ? 0x000f01 : 0x000701;
    const perSampleBytes = isVideo ? 16 : 12;
    const trunPayload = new Uint8Array(8 + samples.length * perSampleBytes);
    writeUint32BE(trunPayload, 0, samples.length);
    // trunPayload[4..7] = data_offset (patched once moof size is known)

    let offset = 8;
    let totalMdatPayload = 0;
    for (let i = 0; i < samples.length; i += 1) {
      const s = samples[i];
      writeUint32BE(trunPayload, offset, Math.max(1, s.duration || (isVideo ? 3000 : 1024)));
      writeUint32BE(trunPayload, offset + 4, s.data.byteLength);
      const flags = isVideo ? (s.isKeyframe ? 0x02000000 : 0x01010000) : 0x02000000;
      writeUint32BE(trunPayload, offset + 8, flags);
      if (isVideo) {
        writeInt32BE(trunPayload, offset + 12, s.cts || 0);
      }
      offset += perSampleBytes;
      totalMdatPayload += s.data.byteLength;
    }

    const trun = makeFullBox("trun", isVideo ? 1 : 0, trunFlags, trunPayload);
    const traf = makeBox("traf", tfhd, tfdt, trun);
    const moof = makeBox("moof", mfhd, traf);

    // Patch trun data_offset inside moof: offset is moof.byteLength + 8 (mdat header)
    const moofBoxes = parseIsoBoxes(moof, 8, moof.byteLength);
    const trafBox = findBox(moofBoxes, "traf");
    if (trafBox) {
      const trafChildren = parseIsoBoxes(moof, trafBox.dataOffset, trafBox.dataEnd);
      const trunBox = findBox(trafChildren, "trun");
      if (trunBox) {
        writeInt32BE(moof, trunBox.dataOffset + 8, moof.byteLength + 8);
      }
    }

    const mdatHeader = new Uint8Array(8);
    writeUint32BE(mdatHeader, 0, 8 + totalMdatPayload);
    mdatHeader.set(asciiBytes("mdat"), 4);

    const parts = [moof, mdatHeader];
    for (let i = 0; i < samples.length; i += 1) {
      parts.push(samples[i].data);
    }
    return concatUint8Arrays(parts);
  }

  // --- MPEG-TS Demuxer + fMP4 Transmuxer ---
  class MpegTsTransmuxer {
    constructor() {
      this.pmtPids = new Set();
      this.elementaryStreams = new Map(); // pid -> streamType
      this.pesBuffers = new Map(); // pid -> Uint8Array[]
      this.unsupportedStreamTypes = new Set();
      this.rawTsChunks = [];

      this.videoPid = null;
      this.audioPid = null;
      this.audioCodec = null; // "aac" | "mp3"
      this.videoTrackId = 1;
      this.audioTrackId = 2;

      this.sps = null;
      this.pps = null;
      this.videoDims = { width: 1280, height: 720 };
      this.audioMeta = null;

      this.pendingVideoSamples = [];
      this.pendingAudioSamples = [];
      this.passthroughAudioChunks = [];

      this.videoBaseDts = null;
      this.videoLastDts = 0;
      this.audioBasePts = null;
      this.audioSamplesCount = 0;

      this.sequenceNumber = 1;
      this.initEmitted = false;
      this.fallbackMode = false;
      this.fallbackReason = null;
    }

    _processPat(payload, payloadUnitStart) {
      let off = 0;
      if (payloadUnitStart) {
        if (payload.byteLength < 1) return;
        off += 1 + payload[0];
      }
      if (off + 8 > payload.byteLength || payload[off] !== 0x00) return;
      const sectionLen = ((payload[off + 1] & 0x0f) << 8) | payload[off + 2];
      const end = Math.min(payload.byteLength - 4, off + 3 + sectionLen - 4);
      for (let i = off + 8; i + 4 <= end; i += 4) {
        const progNum = readUint16BE(payload, i);
        const pmtPid = ((payload[i + 2] & 0x1f) << 8) | payload[i + 3];
        if (progNum !== 0) {
          this.pmtPids.add(pmtPid);
        }
      }
    }

    _processPmt(payload, payloadUnitStart) {
      let off = 0;
      if (payloadUnitStart) {
        if (payload.byteLength < 1) return;
        off += 1 + payload[0];
      }
      if (off + 12 > payload.byteLength || payload[off] !== 0x02) return;
      const sectionLen = ((payload[off + 1] & 0x0f) << 8) | payload[off + 2];
      const progInfoLen = ((payload[off + 10] & 0x0f) << 8) | payload[off + 11];
      const end = Math.min(payload.byteLength - 4, off + 3 + sectionLen - 4);
      let i = off + 12 + progInfoLen;
      while (i + 5 <= end) {
        const streamType = payload[i];
        const esPid = ((payload[i + 1] & 0x1f) << 8) | payload[i + 2];
        const esInfoLen = ((payload[i + 3] & 0x0f) << 8) | payload[i + 4];
        this.elementaryStreams.set(esPid, streamType);
        if (streamType === TS_STREAM_TYPE_H264) {
          if (this.videoPid == null) this.videoPid = esPid;
        } else if (streamType === TS_STREAM_TYPE_AAC_ADTS) {
          if (this.audioPid == null) {
            this.audioPid = esPid;
            this.audioCodec = "aac";
          }
        } else if (streamType === TS_STREAM_TYPE_MP3_1 || streamType === TS_STREAM_TYPE_MP3_2) {
          if (this.audioPid == null) {
            this.audioPid = esPid;
            this.audioCodec = "mp3";
          }
        } else {
          this.unsupportedStreamTypes.add(streamType);
        }
        i += 5 + esInfoLen;
      }
    }

    _flushPesForPid(pid) {
      const chunks = this.pesBuffers.get(pid);
      if (!chunks || chunks.length === 0) return;
      this.pesBuffers.delete(pid);
      const pesBytes = chunks.length === 1 ? chunks[0] : concatUint8Arrays(chunks);
      const parsed = parsePesHeader(pesBytes);
      if (!parsed || parsed.payload.byteLength === 0) return;

      const streamType = this.elementaryStreams.get(pid);
      if (streamType === TS_STREAM_TYPE_H264 || (pid === this.videoPid && !streamType)) {
        this._handleVideoPes(parsed);
      } else if (
        streamType === TS_STREAM_TYPE_AAC_ADTS ||
        (pid === this.audioPid && this.audioCodec === "aac")
      ) {
        this._handleAacPes(parsed);
      } else if (
        streamType === TS_STREAM_TYPE_MP3_1 ||
        streamType === TS_STREAM_TYPE_MP3_2 ||
        (pid === this.audioPid && this.audioCodec === "mp3")
      ) {
        this.passthroughAudioChunks.push(parsed.payload);
      }
    }

    _handleVideoPes(parsed) {
      const nalus = extractAnnexBNalus(parsed.payload);
      if (nalus.length === 0) return;

      const sampleParts = [];
      let isKeyframe = false;
      let hasSlice = false;

      for (let i = 0; i < nalus.length; i += 1) {
        const nalu = nalus[i];
        if (!nalu || nalu.byteLength === 0) continue;
        const nalType = nalu[0] & 0x1f;
        if (nalType === 7) {
          this.sps = new Uint8Array(nalu);
          this.videoDims = parseSpsDimensions(this.sps);
        } else if (nalType === 8) {
          this.pps = new Uint8Array(nalu);
        } else if (nalType === 9) {
          continue; // AUD
        } else {
          if (nalType === 5) isKeyframe = true;
          if (nalType === 1 || nalType === 5) hasSlice = true;
          const framed = new Uint8Array(4 + nalu.byteLength);
          writeUint32BE(framed, 0, nalu.byteLength);
          framed.set(nalu, 4);
          sampleParts.push(framed);
        }
      }

      if (!hasSlice || sampleParts.length === 0) return;

      let dts = parsed.dts != null ? parsed.dts : this.videoLastDts + 3000;
      let pts = parsed.pts != null ? parsed.pts : dts;
      if (this.videoBaseDts == null) {
        this.videoBaseDts = dts;
      }
      const normDts = Math.max(0, dts - this.videoBaseDts);
      const normPts = Math.max(normDts, pts - this.videoBaseDts);
      this.videoLastDts = dts;

      const data = sampleParts.length === 1 ? sampleParts[0] : concatUint8Arrays(sampleParts);
      this.pendingVideoSamples.push({
        dts: normDts,
        cts: normPts - normDts,
        duration: 3000,
        isKeyframe,
        data
      });
    }

    _handleAacPes(parsed) {
      const frames = parseAdtsFrames(parsed.payload);
      if (frames.length === 0) return;

      for (let i = 0; i < frames.length; i += 1) {
        const f = frames[i];
        if (!this.audioMeta) {
          this.audioMeta = {
            audioObjectType: f.audioObjectType,
            freqIndex: f.freqIndex,
            sampleRate: f.sampleRate,
            channelConfig: f.channelConfig
          };
        }
        if (this.audioBasePts == null && parsed.pts != null) {
          this.audioBasePts = parsed.pts;
        }
        this.pendingAudioSamples.push({
          dts: this.audioSamplesCount * 1024,
          cts: 0,
          duration: 1024,
          isKeyframe: true,
          data: new Uint8Array(f.data)
        });
        this.passthroughAudioChunks.push(new Uint8Array(f.rawFrame));
        this.audioSamplesCount += 1;
      }
    }

    _canEmitInitNow() {
      if (this.initEmitted) return false;
      const expectsVideo = this.videoPid != null;
      const expectsAudio = this.audioPid != null && this.audioCodec === "aac";
      if (!expectsVideo) return false;
      if (!this.sps || !this.pps) return false;
      if (expectsAudio && !this.audioMeta) return false;
      return true;
    }

    _drainReadyOutput(isFlush) {
      const fragments = [];
      let initSegment = null;

      if (this.fallbackMode) {
        return {
          supported: false,
          passthrough: true,
          initSegment: null,
          fragments: [],
          passthroughChunks: this.rawTsChunks.splice(0),
          ext: "ts",
          mime: "video/mp2t",
          fallbackReason: this.fallbackReason || "unsupported-codec"
        };
      }

      // Check for audio-only ADTS/MP3 stream when flush or no video PID declared
      if (isFlush && this.videoPid == null && this.audioPid != null) {
        const isMp3 = this.audioCodec === "mp3";
        const chunks = this.passthroughAudioChunks.splice(0);
        if (chunks.length > 0) {
          this.fallbackMode = true;
          return {
            supported: true,
            passthrough: true,
            initSegment: null,
            fragments: [],
            passthroughChunks: chunks,
            ext: isMp3 ? "mp3" : "aac",
            mime: isMp3 ? "audio/mpeg" : "audio/aac",
            fallbackReason: "audio-only-passthrough"
          };
        }
      }

      // If PMT explicitly declared elementary streams with zero supported video/audio codecs, fallback immediately
      if (
        !this.initEmitted &&
        this.pmtPids.size > 0 &&
        this.elementaryStreams.size > 0 &&
        this.videoPid == null &&
        this.audioPid == null &&
        this.unsupportedStreamTypes.size > 0
      ) {
        this.fallbackMode = true;
        this.fallbackReason = "unsupported-codec";
        return {
          supported: false,
          passthrough: true,
          initSegment: null,
          fragments: [],
          passthroughChunks: this.rawTsChunks.splice(0),
          ext: "ts",
          mime: "video/mp2t",
          fallbackReason: "unsupported-codec"
        };
      }

      // If PMT declared unsupported video or no H.264 SPS/PPS found by flush
      if (
        isFlush &&
        !this.initEmitted &&
        (!this.sps || !this.pps || (this.videoPid == null && this.unsupportedStreamTypes.size > 0))
      ) {
        this.fallbackMode = true;
        this.fallbackReason = "unsupported-codec";
        return {
          supported: false,
          passthrough: true,
          initSegment: null,
          fragments: [],
          passthroughChunks: this.rawTsChunks.splice(0),
          ext: "ts",
          mime: "video/mp2t",
          fallbackReason: "unsupported-codec"
        };
      }

      // If video + MP3 audio (MP3 inside TS isn't AAC fMP4), fallback cleanly to TS passthrough
      if (!this.initEmitted && this.videoPid != null && this.audioCodec === "mp3") {
        this.fallbackMode = true;
        this.fallbackReason = "unsupported-audio-codec";
        return {
          supported: false,
          passthrough: true,
          initSegment: null,
          fragments: [],
          passthroughChunks: this.rawTsChunks.splice(0),
          ext: "ts",
          mime: "video/mp2t",
          fallbackReason: "unsupported-audio-codec"
        };
      }

      const readyForInit =
        this._canEmitInitNow() || (isFlush && !this.initEmitted && this.sps && this.pps);

      if (readyForInit) {
        const hasAudio = Boolean(this.audioMeta && this.pendingAudioSamples.length > 0);
        initSegment = buildInitSegment(
          this.videoTrackId,
          { sps: this.sps, pps: this.pps, width: this.videoDims.width, height: this.videoDims.height },
          this.audioTrackId,
          hasAudio ? this.audioMeta : null
        );
        this.initEmitted = true;
        // Release raw TS backup once MP4 transmuxing starts
        this.rawTsChunks.length = 0;
      }

      if (this.initEmitted) {
        // Compute durations from adjacent DTS
        const vSamples = this.pendingVideoSamples;
        const vKeepCount = isFlush ? 0 : Math.min(1, vSamples.length);
        const vEmitCount = vSamples.length - vKeepCount;
        if (vEmitCount > 0) {
          const emitSlice = vSamples.splice(0, vEmitCount);
          for (let i = 0; i < emitSlice.length; i += 1) {
            const nextDts =
              i + 1 < emitSlice.length
                ? emitSlice[i + 1].dts
                : vSamples.length > 0
                  ? vSamples[0].dts
                  : emitSlice[i].dts + 3000;
            emitSlice[i].duration = Math.max(1, nextDts - emitSlice[i].dts);
          }
          const vFrag = buildFragment(
            this.videoTrackId,
            this.sequenceNumber++,
            emitSlice[0].dts,
            emitSlice,
            true
          );
          if (vFrag) fragments.push(vFrag);
        }

        if (this.audioMeta && this.pendingAudioSamples.length > 0) {
          const aSamples = this.pendingAudioSamples.splice(0);
          const aFrag = buildFragment(
            this.audioTrackId,
            this.sequenceNumber++,
            aSamples[0].dts,
            aSamples,
            false
          );
          if (aFrag) fragments.push(aFrag);
        }
      }

      return {
        supported: true,
        passthrough: false,
        initSegment,
        fragments,
        passthroughChunks: [],
        ext: "mp4",
        mime: "video/mp4",
        fallbackReason: null
      };
    }

    pushSegment(rawBytes) {
      const bytes = toUint8Array(rawBytes);
      if (bytes.byteLength === 0) {
        return this._drainReadyOutput(false);
      }

      if (!this.initEmitted) {
        this.rawTsChunks.push(new Uint8Array(bytes));
      }

      if (this.fallbackMode) {
        return this._drainReadyOutput(false);
      }

      if (!isMpegTs(bytes)) {
        // Could be raw ADTS audio or unsupported bytes
        const adts = parseAdtsFrames(bytes);
        if (adts.length > 0 && this.videoPid == null) {
          for (let i = 0; i < adts.length; i += 1) {
            this.passthroughAudioChunks.push(new Uint8Array(adts[i].rawFrame));
          }
          this.audioPid = -1;
          this.audioCodec = "aac";
          return this._drainReadyOutput(false);
        }
        this.fallbackMode = true;
        this.fallbackReason = "not-mpeg-ts";
        return this._drainReadyOutput(false);
      }

      let startOffset = 0;
      while (startOffset < bytes.byteLength && bytes[startOffset] !== TS_SYNC_BYTE) {
        startOffset += 1;
      }

      for (let pos = startOffset; pos + TS_PACKET_SIZE <= bytes.byteLength; pos += TS_PACKET_SIZE) {
        if (bytes[pos] !== TS_SYNC_BYTE) continue;
        const payloadUnitStart = (bytes[pos + 1] & 0x40) !== 0;
        const pid = ((bytes[pos + 1] & 0x1f) << 8) | bytes[pos + 2];
        const afControl = (bytes[pos + 3] >> 4) & 0x03;

        let payloadOff = pos + 4;
        if (afControl === 2 || afControl === 3) {
          if (payloadOff >= pos + TS_PACKET_SIZE) continue;
          const afLen = bytes[payloadOff];
          payloadOff += 1 + afLen;
        }
        if (afControl === 0 || afControl === 2 || payloadOff >= pos + TS_PACKET_SIZE) {
          continue;
        }

        const payload = bytes.subarray(payloadOff, pos + TS_PACKET_SIZE);
        if (pid === 0x0000) {
          this._processPat(payload, payloadUnitStart);
        } else if (this.pmtPids.has(pid)) {
          this._processPmt(payload, payloadUnitStart);
        } else if (
          this.elementaryStreams.has(pid) ||
          pid === this.videoPid ||
          pid === this.audioPid
        ) {
          if (payloadUnitStart) {
            this._flushPesForPid(pid);
            this.pesBuffers.set(pid, [new Uint8Array(payload)]);
          } else {
            let list = this.pesBuffers.get(pid);
            if (list) {
              list.push(new Uint8Array(payload));
            }
          }
        }
      }

      return this._drainReadyOutput(false);
    }

    flush() {
      const pids = Array.from(this.pesBuffers.keys());
      for (let i = 0; i < pids.length; i += 1) {
        this._flushPesForPid(pids[i]);
      }
      return this._drainReadyOutput(true);
    }
  }

  // --- fMP4 Multi-Track Merger ---
  function rewriteTrackIdInTrak(trakRaw, newTrackId) {
    const out = new Uint8Array(trakRaw);
    const children = parseIsoBoxes(out, 8, out.byteLength);
    const tkhd = findBox(children, "tkhd");
    if (tkhd && tkhd.dataOffset + 16 <= out.byteLength) {
      const version = out[tkhd.dataOffset];
      const trackIdPos = tkhd.dataOffset + (version === 1 ? 20 : 12);
      if (trackIdPos + 4 <= tkhd.dataEnd) {
        writeUint32BE(out, trackIdPos, newTrackId);
      }
    }
    return out;
  }

  function rewriteTrackIdInTrex(trexRaw, newTrackId) {
    const out = new Uint8Array(trexRaw);
    if (out.byteLength >= 16) {
      writeUint32BE(out, 12, newTrackId);
    }
    return out;
  }

  function getTrakHandlerType(trakRaw) {
    const children = parseIsoBoxes(trakRaw, 8, trakRaw.byteLength);
    const mdia = findBox(children, "mdia");
    if (!mdia) return "";
    const mdiaChildren = parseIsoBoxes(trakRaw, mdia.dataOffset, mdia.dataEnd);
    const hdlr = findBox(mdiaChildren, "hdlr");
    if (!hdlr || hdlr.dataOffset + 12 > hdlr.dataEnd) return "";
    return readAscii(trakRaw, hdlr.dataOffset + 8, 4);
  }

  function mergeFmp4Init(videoInitRaw, audioInitRaw) {
    const vBytes = toUint8Array(videoInitRaw);
    const aBytes = toUint8Array(audioInitRaw);

    const vTop = parseIsoBoxes(vBytes);
    const aTop = parseIsoBoxes(aBytes);

    const vFtyp = findBox(vTop, "ftyp");
    const vMoov = findBox(vTop, "moov");
    const aMoov = findBox(aTop, "moov");
    if (!vMoov || !aMoov) {
      throw new Error("mergeFmp4Init requires valid moov boxes in both init segments");
    }

    const vMoovChildren = parseIsoBoxes(vBytes, vMoov.dataOffset, vMoov.dataEnd);
    const aMoovChildren = parseIsoBoxes(aBytes, aMoov.dataOffset, aMoov.dataEnd);

    const mvhdBox = findBox(vMoovChildren, "mvhd");
    if (!mvhdBox) {
      throw new Error("Video moov missing mvhd");
    }
    const mvhdOut = new Uint8Array(mvhdBox.raw);
    const mvhdVer = mvhdOut[8];
    const nextTrackIdOffset = 8 + (mvhdVer === 1 ? 108 : 96);
    if (nextTrackIdOffset + 4 <= mvhdOut.byteLength) {
      writeUint32BE(mvhdOut, nextTrackIdOffset, 3);
    }

    const vTraks = findBoxes(vMoovChildren, "trak");
    const aTraks = findBoxes(aMoovChildren, "trak");
    const vTrak =
      vTraks.find((t) => getTrakHandlerType(t.raw) === "vide") || vTraks[0];
    const aTrak =
      aTraks.find((t) => getTrakHandlerType(t.raw) === "soun") || aTraks[0];

    if (!vTrak || !aTrak) {
      throw new Error("Missing video or audio trak box");
    }

    const vTrakOut = rewriteTrackIdInTrak(vTrak.raw, 1);
    const aTrakOut = rewriteTrackIdInTrak(aTrak.raw, 2);

    const vMvex = findBox(vMoovChildren, "mvex");
    const aMvex = findBox(aMoovChildren, "mvex");

    const mvexChildrenOut = [];
    let vTrexOut = null;
    let aTrexOut = null;

    if (vMvex) {
      const vMvexKids = parseIsoBoxes(vBytes, vMvex.dataOffset, vMvex.dataEnd);
      const mehd = findBox(vMvexKids, "mehd");
      if (mehd) mvexChildrenOut.push(new Uint8Array(mehd.raw));
      const vTrex = findBox(vMvexKids, "trex");
      if (vTrex) vTrexOut = rewriteTrackIdInTrex(vTrex.raw, 1);
    }
    if (aMvex) {
      const aMvexKids = parseIsoBoxes(aBytes, aMvex.dataOffset, aMvex.dataEnd);
      const aTrex = findBox(aMvexKids, "trex");
      if (aTrex) aTrexOut = rewriteTrackIdInTrex(aTrex.raw, 2);
    }

    if (!vTrexOut) vTrexOut = buildTrexBox(1);
    if (!aTrexOut) aTrexOut = buildTrexBox(2);
    mvexChildrenOut.push(vTrexOut, aTrexOut);

    const mvexOut = makeBox("mvex", ...mvexChildrenOut);
    const moovOut = makeBox("moov", mvhdOut, vTrakOut, aTrakOut, mvexOut);
    const ftypOut = vFtyp
      ? new Uint8Array(vFtyp.raw)
      : makeBox(
          "ftyp",
          asciiBytes("isom"),
          new Uint8Array([0, 0, 2, 0]),
          asciiBytes("isom"),
          asciiBytes("iso6"),
          asciiBytes("mp41")
        );

    return concatUint8Arrays([ftypOut, moovOut]);
  }

  function patchFragmentTrackId(fragRaw, trackId, sequenceNumber) {
    const src = toUint8Array(fragRaw);
    const out = new Uint8Array(src);
    const topBoxes = parseIsoBoxes(out, 0, out.byteLength);

    for (let i = 0; i < topBoxes.length; i += 1) {
      const box = topBoxes[i];
      if (box.type === "sidx" && trackId != null && box.dataOffset + 8 <= box.dataEnd) {
        writeUint32BE(out, box.dataOffset + 4, trackId);
      } else if (box.type === "moof") {
        const moofKids = parseIsoBoxes(out, box.dataOffset, box.dataEnd);
        for (let j = 0; j < moofKids.length; j += 1) {
          const mk = moofKids[j];
          if (mk.type === "mfhd" && sequenceNumber != null && mk.dataOffset + 8 <= mk.dataEnd) {
            writeUint32BE(out, mk.dataOffset + 4, sequenceNumber);
          } else if (mk.type === "traf" && trackId != null) {
            const trafKids = parseIsoBoxes(out, mk.dataOffset, mk.dataEnd);
            for (let k = 0; k < trafKids.length; k += 1) {
              const tk = trafKids[k];
              if (tk.type === "tfhd" && tk.dataOffset + 8 <= tk.dataEnd) {
                writeUint32BE(out, tk.dataOffset + 4, trackId);
              }
            }
          }
        }
      }
    }

    return out;
  }

  class Fmp4TrackMerger {
    constructor() {
      this.sequenceNumber = 1;
      this.initSegment = null;
    }

    mergeInit(videoInit, audioInit) {
      this.initSegment = mergeFmp4Init(videoInit, audioInit);
      return this.initSegment;
    }

    processVideoFragment(fragBytes) {
      return patchFragmentTrackId(fragBytes, 1, this.sequenceNumber++);
    }

    processAudioFragment(fragBytes) {
      return patchFragmentTrackId(fragBytes, 2, this.sequenceNumber++);
    }
  }

  function isWebm(rawBytes) {
    const bytes = toUint8Array(rawBytes);
    return (
      bytes.byteLength >= 4 &&
      bytes[0] === 0x1a &&
      bytes[1] === 0x45 &&
      bytes[2] === 0xdf &&
      bytes[3] === 0xa3
    );
  }

  function extractIsoInitAndFragments(chunksOrBytes) {
    const full = Array.isArray(chunksOrBytes)
      ? concatUint8Arrays(chunksOrBytes.map(toUint8Array))
      : toUint8Array(chunksOrBytes);
    const boxes = parseIsoBoxes(full, 0, full.byteLength);

    const epochs = [];
    let currentEpoch = null;
    let lastFtyp = null;
    let pendingPrefix = [];

    function ensureEpoch() {
      if (!currentEpoch) {
        currentEpoch = { ftyp: lastFtyp, moov: null, fragments: [], fragmentBytes: 0 };
        epochs.push(currentEpoch);
      }
      return currentEpoch;
    }

    for (let i = 0; i < boxes.length; i += 1) {
      const box = boxes[i];
      if (box.type === "ftyp") {
        lastFtyp = box.raw;
        if (!currentEpoch || currentEpoch.fragments.length > 0) {
          currentEpoch = { ftyp: box.raw, moov: null, fragments: [], fragmentBytes: 0 };
          epochs.push(currentEpoch);
          pendingPrefix = [];
        } else {
          // Replace any earlier duplicate ftyp before fragments
          currentEpoch.ftyp = box.raw;
          currentEpoch.moov = null;
        }
      } else if (box.type === "moov") {
        if (!currentEpoch || currentEpoch.fragments.length > 0) {
          currentEpoch = { ftyp: lastFtyp, moov: box.raw, fragments: [], fragmentBytes: 0 };
          epochs.push(currentEpoch);
          pendingPrefix = [];
        } else {
          // Keep latest moov before fragments instead of concatenating duplicates
          if (!currentEpoch.ftyp && lastFtyp) {
            currentEpoch.ftyp = lastFtyp;
          }
          currentEpoch.moov = box.raw;
        }
      } else if (box.type === "styp" || box.type === "sidx") {
        pendingPrefix.push(box.raw);
      } else if (box.type === "moof") {
        const ep = ensureEpoch();
        const fragParts = pendingPrefix.splice(0);
        fragParts.push(box.raw);
        if (i + 1 < boxes.length && boxes[i + 1].type === "mdat") {
          fragParts.push(boxes[i + 1].raw);
          i += 1;
        }
        const frag = fragParts.length === 1 ? fragParts[0] : concatUint8Arrays(fragParts);
        ep.fragments.push(frag);
        ep.fragmentBytes += frag.byteLength;
      } else if (box.type === "mdat") {
        const ep = ensureEpoch();
        ep.fragments.push(box.raw);
        ep.fragmentBytes += box.raw.byteLength;
      }
    }

    let chosen = null;
    for (let i = 0; i < epochs.length; i += 1) {
      const ep = epochs[i];
      if (!chosen) {
        chosen = ep;
        continue;
      }
      const epHasInitAndFrags = Boolean(ep.moov && ep.fragments.length > 0);
      const chosenHasInitAndFrags = Boolean(chosen.moov && chosen.fragments.length > 0);
      if (epHasInitAndFrags && !chosenHasInitAndFrags) {
        chosen = ep;
      } else if (epHasInitAndFrags === chosenHasInitAndFrags) {
        if (ep.fragmentBytes > chosen.fragmentBytes) {
          chosen = ep;
        } else if (ep.fragmentBytes === chosen.fragmentBytes) {
          // Tie-break: prefer latest epoch with a moov
          if (ep.moov || !chosen.moov) {
            chosen = ep;
          }
        }
      }
    }

    let initBytes = null;
    if (chosen && (chosen.ftyp || chosen.moov)) {
      const initParts = [];
      if (chosen.ftyp) initParts.push(chosen.ftyp);
      if (chosen.moov) initParts.push(chosen.moov);
      initBytes = initParts.length === 1 ? initParts[0] : concatUint8Arrays(initParts);
    }

    return {
      initBytes,
      fragments: chosen ? chosen.fragments : [],
      raw: full
    };
  }

  // --- Pure JS WebM EBML Parser & Dual-Track Merger ---
  const EBML_ID_EBML = 0x1a45dfa3;
  const EBML_ID_SEGMENT = 0x18538067;
  const EBML_ID_SEEKHEAD = 0x114d9b74;
  const EBML_ID_INFO = 0x1549a966;
  const EBML_ID_TRACKS = 0x1654ae6b;
  const EBML_ID_CLUSTER = 0x1f43b675;
  const EBML_ID_CUES = 0x1c53bb6b;
  const EBML_ID_CHAPTERS = 0x1043a770;
  const EBML_ID_TAGS = 0x1254c367;
  const EBML_ID_ATTACHMENTS = 0x1941a469;

  const EBML_ID_TIMECODE_SCALE = 0x2ad7b1;
  const EBML_ID_DURATION = 0x4489;
  const EBML_ID_TRACK_ENTRY = 0xae;
  const EBML_ID_TRACK_NUMBER = 0xd7;
  const EBML_ID_TRACK_UID = 0x73c5;
  const EBML_ID_TRACK_TYPE = 0x83;
  const EBML_ID_CODEC_ID = 0x86;
  const EBML_ID_TIMECODE = 0xe7;
  const EBML_ID_SIMPLE_BLOCK = 0xa3;
  const EBML_ID_BLOCK_GROUP = 0xa0;
  const EBML_ID_BLOCK = 0xa1;
  const EBML_ID_BLOCK_DURATION = 0x9b;
  const EBML_ID_REFERENCE_BLOCK = 0xfb;

  const WEBM_SEGMENT_LEVEL1_IDS = new Set([
    EBML_ID_SEEKHEAD,
    EBML_ID_INFO,
    EBML_ID_TRACKS,
    EBML_ID_CLUSTER,
    EBML_ID_CUES,
    EBML_ID_CHAPTERS,
    EBML_ID_TAGS,
    EBML_ID_ATTACHMENTS
  ]);

  function readEbmlId(buf, pos, end) {
    if (pos >= end) return null;
    const b0 = buf[pos];
    if (b0 === 0) return null;
    let len = 1;
    let mask = 0x80;
    while (len <= 4 && (b0 & mask) === 0) {
      mask >>= 1;
      len += 1;
    }
    if (len > 4 || pos + len > end) return null;
    let id = 0;
    for (let i = 0; i < len; i += 1) {
      id = id * 256 + buf[pos + i];
    }
    return { id, length: len };
  }

  function readEbmlVint(buf, pos, end) {
    if (pos >= end) return null;
    const b0 = buf[pos];
    if (b0 === 0) return null;
    let len = 1;
    let mask = 0x80;
    while (len <= 8 && (b0 & mask) === 0) {
      mask >>= 1;
      len += 1;
    }
    if (len > 8 || pos + len > end) return null;
    let val = BigInt(b0 & (mask - 1));
    let allOnes = BigInt(mask - 1);
    for (let i = 1; i < len; i += 1) {
      val = (val << 8n) | BigInt(buf[pos + i]);
      allOnes = (allOnes << 8n) | 0xffn;
    }
    const isUnknown = val === allOnes;
    return {
      value: isUnknown ? -1 : Number(val),
      valueBig: val,
      length: len,
      isUnknown
    };
  }

  function encodeEbmlId(id) {
    let val = BigInt(id);
    const bytes = [];
    while (val > 0n) {
      bytes.push(Number(val & 0xffn));
      val >>= 8n;
    }
    if (bytes.length === 0) bytes.push(0);
    bytes.reverse();
    return new Uint8Array(bytes);
  }

  function encodeEbmlSize(sizeVal, forcedLen = 0) {
    const vBig = BigInt(sizeVal);
    if (forcedLen === 8) {
      const out = new Uint8Array(8);
      let rem = vBig;
      for (let i = 7; i >= 1; i -= 1) {
        out[i] = Number(rem & 0xffn);
        rem >>= 8n;
      }
      out[0] = 0x01;
      return out;
    }
    let len = forcedLen > 0 ? forcedLen : 1;
    while (len < 8 && vBig >= (1n << BigInt(7 * len)) - 1n) {
      len += 1;
    }
    const out = new Uint8Array(len);
    let rem = vBig;
    for (let i = len - 1; i >= 0; i -= 1) {
      out[i] = Number(rem & 0xffn);
      rem >>= 8n;
    }
    out[0] |= 1 << (8 - len);
    return out;
  }

  function readEbmlUint(buf, off, len) {
    let v = 0n;
    for (let i = 0; i < len; i += 1) {
      v = (v << 8n) | BigInt(buf[off + i]);
    }
    return Number(v);
  }

  function readEbmlSignedInt(buf, off, len) {
    if (len <= 0) return 0;
    let v = 0n;
    for (let i = 0; i < len; i += 1) {
      v = (v << 8n) | BigInt(buf[off + i]);
    }
    const signBit = 1n << BigInt(len * 8 - 1);
    if ((v & signBit) !== 0n) {
      v -= 1n << BigInt(len * 8);
    }
    return Number(v);
  }

  function encodeEbmlUint(val) {
    let v = BigInt(Math.max(0, Math.floor(Number(val) || 0)));
    if (v === 0n) return new Uint8Array([0]);
    const bytes = [];
    while (v > 0n) {
      bytes.push(Number(v & 0xffn));
      v >>= 8n;
    }
    bytes.reverse();
    return new Uint8Array(bytes);
  }

  function encodeEbmlSignedInt(val) {
    const n = Math.trunc(Number(val) || 0);
    let len = 1;
    while (len < 8) {
      const min = -(1n << BigInt(len * 8 - 1));
      const max = (1n << BigInt(len * 8 - 1)) - 1n;
      const bn = BigInt(n);
      if (bn >= min && bn <= max) break;
      len += 1;
    }
    let u = BigInt(n);
    if (u < 0n) {
      u = (1n << BigInt(len * 8)) + u;
    }
    const out = new Uint8Array(len);
    for (let i = len - 1; i >= 0; i -= 1) {
      out[i] = Number(u & 0xffn);
      u >>= 8n;
    }
    return out;
  }

  function readEbmlFloat(buf, off, len) {
    if (len === 4) {
      return new DataView(buf.buffer, buf.byteOffset + off, 4).getFloat32(0, false);
    }
    if (len === 8) {
      return new DataView(buf.buffer, buf.byteOffset + off, 8).getFloat64(0, false);
    }
    return 0;
  }

  function encodeEbmlFloat64(val) {
    const out = new Uint8Array(8);
    new DataView(out.buffer).setFloat64(0, Number(val) || 0, false);
    return out;
  }

  function makeEbmlElement(id, payloadBytes, forcedSizeLen = 0) {
    const payload = toUint8Array(payloadBytes);
    return concatUint8Arrays([
      encodeEbmlId(id),
      encodeEbmlSize(payload.byteLength, forcedSizeLen),
      payload
    ]);
  }

  function makeEbmlUintElement(id, val) {
    return makeEbmlElement(id, encodeEbmlUint(val));
  }

  function makeEbmlStringElement(id, str) {
    return makeEbmlElement(id, asciiBytes(str));
  }

  function parseEbmlChildren(buf, start, end) {
    const children = [];
    let pos = start;
    while (pos < end) {
      const idInfo = readEbmlId(buf, pos, end);
      if (!idInfo) break;
      const sizeInfo = readEbmlVint(buf, pos + idInfo.length, end);
      if (!sizeInfo) break;
      const headerSize = idInfo.length + sizeInfo.length;
      const dataStart = pos + headerSize;
      const dataEnd = sizeInfo.isUnknown ? end : Math.min(end, dataStart + sizeInfo.value);
      if (dataEnd < dataStart) break;
      children.push({
        id: idInfo.id,
        offset: pos,
        headerSize,
        dataOffset: dataStart,
        dataEnd,
        isUnknown: sizeInfo.isUnknown,
        data: buf.subarray(dataStart, dataEnd),
        raw: buf.subarray(pos, dataEnd)
      });
      if (sizeInfo.isUnknown) {
        pos = dataEnd;
        break;
      }
      pos = dataEnd;
    }
    return children;
  }

  function parseBlockBinary(blockData) {
    if (!blockData || blockData.byteLength < 4) return null;
    const trackVint = readEbmlVint(blockData, 0, blockData.byteLength);
    if (!trackVint || trackVint.isUnknown) return null;
    const relOff = trackVint.length;
    if (relOff + 3 > blockData.byteLength) return null;
    let relTimecode = (blockData[relOff] << 8) | blockData[relOff + 1];
    if (relTimecode >= 0x8000) relTimecode -= 0x10000;
    const flags = blockData[relOff + 2];
    const payload = blockData.subarray(relOff + 3);
    return {
      trackNumber: trackVint.value,
      relTimecode,
      flags,
      payload
    };
  }

  function parseTrackEntryNode(entryData) {
    const kids = parseEbmlChildren(entryData, 0, entryData.byteLength);
    let trackNumber = null;
    let trackUid = null;
    let trackType = null;
    let codecId = "";
    const preservedChildren = [];

    for (let i = 0; i < kids.length; i += 1) {
      const k = kids[i];
      if (k.id === EBML_ID_TRACK_NUMBER) {
        trackNumber = readEbmlUint(k.data, 0, k.data.byteLength);
      } else if (k.id === EBML_ID_TRACK_UID) {
        trackUid = readEbmlUint(k.data, 0, k.data.byteLength);
      } else if (k.id === EBML_ID_TRACK_TYPE) {
        trackType = readEbmlUint(k.data, 0, k.data.byteLength);
        preservedChildren.push(new Uint8Array(k.raw));
      } else if (k.id === EBML_ID_CODEC_ID) {
        codecId = readAscii(k.data, 0, k.data.byteLength);
        preservedChildren.push(new Uint8Array(k.raw));
      } else {
        preservedChildren.push(new Uint8Array(k.raw));
      }
    }

    return {
      trackNumber,
      trackUid,
      trackType,
      codecId,
      preservedChildren
    };
  }

  function parseWebmTrackStream(rawInput) {
    const buf = Array.isArray(rawInput)
      ? concatUint8Arrays(rawInput.map(toUint8Array))
      : toUint8Array(rawInput);
    const end = buf.byteLength;

    let timecodeScale = 1_000_000;
    let durationRaw = 0;
    let durationMs = 0;
    let tracks = [];
    const blocks = [];

    let pos = 0;
    while (pos < end) {
      const idInfo = readEbmlId(buf, pos, end);
      if (!idInfo) break;
      const sizeInfo = readEbmlVint(buf, pos + idInfo.length, end);
      if (!sizeInfo) break;

      const dataStart = pos + idInfo.length + sizeInfo.length;

      if (idInfo.id === EBML_ID_EBML) {
        const ebmlEnd = sizeInfo.isUnknown ? end : Math.min(end, dataStart + sizeInfo.value);
        pos = ebmlEnd;
        continue;
      }

      if (idInfo.id === EBML_ID_SEGMENT) {
        const segEnd = sizeInfo.isUnknown ? end : Math.min(end, dataStart + sizeInfo.value);
        let segPos = dataStart;

        while (segPos < segEnd) {
          const childId = readEbmlId(buf, segPos, segEnd);
          if (!childId) break;
          if (childId.id === EBML_ID_EBML || childId.id === EBML_ID_SEGMENT) {
            break;
          }
          const childSize = readEbmlVint(buf, segPos + childId.length, segEnd);
          if (!childSize) break;
          const childDataStart = segPos + childId.length + childSize.length;

          if (childId.id === EBML_ID_CLUSTER) {
            const clusterLimit = childSize.isUnknown
              ? segEnd
              : Math.min(segEnd, childDataStart + childSize.value);
            let cPos = childDataStart;
            let clusterTimecode = 0;

            while (cPos < clusterLimit) {
              const cid = readEbmlId(buf, cPos, clusterLimit);
              if (!cid) break;
              if (
                childSize.isUnknown &&
                (WEBM_SEGMENT_LEVEL1_IDS.has(cid.id) ||
                  cid.id === EBML_ID_EBML ||
                  cid.id === EBML_ID_SEGMENT)
              ) {
                break;
              }
              const csz = readEbmlVint(buf, cPos + cid.length, clusterLimit);
              if (!csz) break;
              const cDataStart = cPos + cid.length + csz.length;
              const cDataEnd = csz.isUnknown
                ? clusterLimit
                : Math.min(clusterLimit, cDataStart + csz.value);
              if (cDataEnd < cDataStart) break;
              const cData = buf.subarray(cDataStart, cDataEnd);

              if (cid.id === EBML_ID_TIMECODE) {
                clusterTimecode = readEbmlUint(cData, 0, cData.byteLength);
              } else if (cid.id === EBML_ID_SIMPLE_BLOCK) {
                const blk = parseBlockBinary(cData);
                if (blk) {
                  const absTimecode = Math.round(
                    (clusterTimecode + blk.relTimecode) * (timecodeScale / 1_000_000)
                  );
                  blocks.push({
                    kind: "SimpleBlock",
                    trackNumber: blk.trackNumber,
                    absTimecode,
                    flags: blk.flags,
                    isKeyframe: (blk.flags & 0x80) !== 0,
                    payload: blk.payload,
                    extraChildren: null
                  });
                }
              } else if (cid.id === EBML_ID_BLOCK_GROUP) {
                const bgKids = parseEbmlChildren(buf, cDataStart, cDataEnd);
                let parsedBlk = null;
                let hasRefBlock = false;
                const extraChildren = [];
                const scaleFactor = timecodeScale / 1_000_000;

                for (let b = 0; b < bgKids.length; b += 1) {
                  const bk = bgKids[b];
                  if (bk.id === EBML_ID_BLOCK) {
                    parsedBlk = parseBlockBinary(bk.data);
                  } else if (bk.id === EBML_ID_REFERENCE_BLOCK) {
                    hasRefBlock = true;
                    if (timecodeScale === 1_000_000) {
                      extraChildren.push(new Uint8Array(bk.raw));
                    } else {
                      const scaledRef = Math.round(
                        readEbmlSignedInt(bk.data, 0, bk.data.byteLength) * scaleFactor
                      );
                      extraChildren.push(
                        makeEbmlElement(EBML_ID_REFERENCE_BLOCK, encodeEbmlSignedInt(scaledRef))
                      );
                    }
                  } else if (bk.id === EBML_ID_BLOCK_DURATION) {
                    if (timecodeScale === 1_000_000) {
                      extraChildren.push(new Uint8Array(bk.raw));
                    } else {
                      const scaledDur = Math.max(
                        1,
                        Math.round(readEbmlUint(bk.data, 0, bk.data.byteLength) * scaleFactor)
                      );
                      extraChildren.push(makeEbmlUintElement(EBML_ID_BLOCK_DURATION, scaledDur));
                    }
                  } else {
                    // DiscardPadding (0x75A2) is in nanoseconds regardless of TimecodeScale
                    extraChildren.push(new Uint8Array(bk.raw));
                  }
                }

                if (parsedBlk) {
                  const absTimecode = Math.round(
                    (clusterTimecode + parsedBlk.relTimecode) * scaleFactor
                  );
                  blocks.push({
                    kind: "BlockGroup",
                    trackNumber: parsedBlk.trackNumber,
                    absTimecode,
                    flags: parsedBlk.flags,
                    isKeyframe: !hasRefBlock,
                    payload: parsedBlk.payload,
                    extraChildren
                  });
                }
              }

              cPos = cDataEnd;
            }

            segPos = childSize.isUnknown ? cPos : clusterLimit;
            continue;
          }

          const childEnd = childSize.isUnknown
            ? segEnd
            : Math.min(segEnd, childDataStart + childSize.value);
          if (childEnd < childDataStart) break;

          if (childId.id === EBML_ID_INFO) {
            const infoKids = parseEbmlChildren(buf, childDataStart, childEnd);
            for (let k = 0; k < infoKids.length; k += 1) {
              const ik = infoKids[k];
              if (ik.id === EBML_ID_TIMECODE_SCALE) {
                const sc = readEbmlUint(ik.data, 0, ik.data.byteLength);
                if (sc > 0) timecodeScale = sc;
              } else if (ik.id === EBML_ID_DURATION) {
                durationRaw = readEbmlFloat(ik.data, 0, ik.data.byteLength);
              }
            }
            if (durationRaw > 0) {
              durationMs = durationRaw * (timecodeScale / 1_000_000);
            }
          } else if (childId.id === EBML_ID_TRACKS) {
            const trackKids = parseEbmlChildren(buf, childDataStart, childEnd);
            const parsedTracks = [];
            for (let k = 0; k < trackKids.length; k += 1) {
              if (trackKids[k].id === EBML_ID_TRACK_ENTRY) {
                parsedTracks.push(parseTrackEntryNode(trackKids[k].data));
              }
            }
            if (parsedTracks.length > 0) {
              tracks = parsedTracks;
            }
          }

          segPos = childEnd;
        }

        pos = sizeInfo.isUnknown ? segPos : segEnd;
        continue;
      }

      const elemEnd = sizeInfo.isUnknown ? end : Math.min(end, dataStart + sizeInfo.value);
      if (elemEnd <= pos) break;
      pos = elemEnd;
    }

    return {
      timecodeScale,
      duration: durationRaw,
      durationMs,
      tracks,
      blocks
    };
  }

  function buildRewrittenTrackEntry(trackInfo, newTrackNumber, newTrackUid) {
    const parts = [
      makeEbmlUintElement(EBML_ID_TRACK_NUMBER, newTrackNumber),
      makeEbmlUintElement(EBML_ID_TRACK_UID, newTrackUid),
      ...trackInfo.preservedChildren
    ];
    return makeEbmlElement(EBML_ID_TRACK_ENTRY, concatUint8Arrays(parts));
  }

  function buildEbmlHeaderWebm() {
    const body = concatUint8Arrays([
      makeEbmlUintElement(0x4286, 1), // EBMLVersion
      makeEbmlUintElement(0x42f7, 1), // EBMLReadVersion
      makeEbmlUintElement(0x42f2, 4), // EBMLMaxIDLength
      makeEbmlUintElement(0x42f3, 8), // EBMLMaxSizeLength
      makeEbmlStringElement(0x4282, "webm"), // DocType
      makeEbmlUintElement(0x4287, 4), // DocTypeVersion
      makeEbmlUintElement(0x4285, 2) // DocTypeReadVersion
    ]);
    return makeEbmlElement(EBML_ID_EBML, body);
  }

  function buildWebmBlockElement(blk, clusterStartTc) {
    const relTc = Math.max(-32768, Math.min(32767, blk.absTimecode - clusterStartTc));
    const header = new Uint8Array(4);
    header[0] = blk.outTrackNum === 1 ? 0x81 : 0x82;
    header[1] = (relTc >> 8) & 0xff;
    header[2] = relTc & 0xff;
    header[3] = blk.flags & 0xff;
    const blockPayload = concatUint8Arrays([header, blk.payload]);

    if (blk.kind === "BlockGroup") {
      const children = [
        makeEbmlElement(EBML_ID_BLOCK, blockPayload),
        ...(Array.isArray(blk.extraChildren) ? blk.extraChildren : [])
      ];
      return makeEbmlElement(EBML_ID_BLOCK_GROUP, concatUint8Arrays(children));
    }
    return makeEbmlElement(EBML_ID_SIMPLE_BLOCK, blockPayload);
  }

  class WebmTrackMerger {
    static mergeToChunks(videoRaw, audioRaw) {
      const vStream = parseWebmTrackStream(videoRaw);
      const aStream = parseWebmTrackStream(audioRaw);

      const vTrack =
        vStream.tracks.find((t) => t.trackType === 1) || vStream.tracks[0];
      const aTrack =
        aStream.tracks.find((t) => t.trackType === 2) || aStream.tracks[0];

      if (!vTrack || !aTrack) {
        throw new Error("WebmTrackMerger requires valid TrackEntry in both video and audio streams");
      }

      const vTrackNum = vTrack.trackNumber;
      const aTrackNum = aTrack.trackNumber;

      const combinedBlocks = [];
      let origIndex = 0;

      for (let i = 0; i < vStream.blocks.length; i += 1) {
        const b = vStream.blocks[i];
        if (vTrackNum != null && b.trackNumber !== vTrackNum && vStream.tracks.length > 1) {
          continue;
        }
        combinedBlocks.push({
          kind: b.kind,
          outTrackNum: 1,
          absTimecode: b.absTimecode,
          flags: b.flags,
          isKeyframe: b.isKeyframe,
          payload: b.payload,
          extraChildren: b.extraChildren,
          origIndex: origIndex++
        });
      }

      for (let i = 0; i < aStream.blocks.length; i += 1) {
        const b = aStream.blocks[i];
        if (aTrackNum != null && b.trackNumber !== aTrackNum && aStream.tracks.length > 1) {
          continue;
        }
        combinedBlocks.push({
          kind: b.kind,
          outTrackNum: 2,
          absTimecode: b.absTimecode,
          flags: b.flags,
          isKeyframe: b.isKeyframe,
          payload: b.payload,
          extraChildren: b.extraChildren,
          origIndex: origIndex++
        });
      }

      combinedBlocks.sort((a, b) => {
        if (a.absTimecode !== b.absTimecode) {
          return a.absTimecode - b.absTimecode;
        }
        const aVidKey = a.outTrackNum === 1 && a.isKeyframe ? 1 : 0;
        const bVidKey = b.outTrackNum === 1 && b.isKeyframe ? 1 : 0;
        if (aVidKey !== bVidKey) {
          return bVidKey - aVidKey;
        }
        if (a.outTrackNum !== b.outTrackNum) {
          return a.outTrackNum - b.outTrackNum;
        }
        return a.origIndex - b.origIndex;
      });

      const MAX_CLUSTER_BYTES = 4 * 1024 * 1024;
      const clusters = [];
      let curClusterTc = 0;
      let curElements = [];
      let curBytes = 0;

      function flushCluster() {
        if (curElements.length === 0) return;
        const tcEl = makeEbmlUintElement(EBML_ID_TIMECODE, Math.max(0, curClusterTc));
        const clusterPayload = concatUint8Arrays([tcEl, ...curElements]);
        clusters.push(makeEbmlElement(EBML_ID_CLUSTER, clusterPayload));
        curElements = [];
        curBytes = 0;
      }

      for (let i = 0; i < combinedBlocks.length; i += 1) {
        const blk = combinedBlocks[i];
        const isFirst = curElements.length === 0;
        const delta = blk.absTimecode - curClusterTc;
        const needNewCluster =
          isFirst ||
          delta > 30000 ||
          delta < -32000 ||
          (blk.outTrackNum === 1 && blk.isKeyframe && delta >= 2000) ||
          curBytes > MAX_CLUSTER_BYTES;

        if (needNewCluster) {
          if (!isFirst) {
            flushCluster();
          }
          curClusterTc = Math.max(0, blk.absTimecode);
        }

        const blockEl = buildWebmBlockElement(blk, curClusterTc);
        curElements.push(blockEl);
        curBytes += blockEl.byteLength;
      }
      flushCluster();

      let maxBlockTc = 0;
      if (combinedBlocks.length > 0) {
        maxBlockTc = combinedBlocks[combinedBlocks.length - 1].absTimecode;
      }
      const durationMs = Math.max(
        vStream.durationMs || 0,
        aStream.durationMs || 0,
        maxBlockTc > 0 ? maxBlockTc : 0
      );

      const ebmlEl = buildEbmlHeaderWebm();
      const infoChildren = [
        makeEbmlUintElement(EBML_ID_TIMECODE_SCALE, 1_000_000),
        makeEbmlElement(EBML_ID_DURATION, encodeEbmlFloat64(durationMs)),
        makeEbmlStringElement(0x4d80, "MediaSieve"),
        makeEbmlStringElement(0x5741, "MediaSieve")
      ];
      const infoEl = makeEbmlElement(EBML_ID_INFO, concatUint8Arrays(infoChildren));

      const vEntryEl = buildRewrittenTrackEntry(vTrack, 1, 1);
      const aEntryEl = buildRewrittenTrackEntry(aTrack, 2, 2);
      const tracksEl = makeEbmlElement(EBML_ID_TRACKS, concatUint8Arrays([vEntryEl, aEntryEl]));

      let clustersTotalBytes = 0;
      for (let i = 0; i < clusters.length; i += 1) {
        clustersTotalBytes += clusters[i].byteLength;
      }

      const segmentPayloadSize = infoEl.byteLength + tracksEl.byteLength + clustersTotalBytes;
      const segmentHeader = concatUint8Arrays([
        encodeEbmlId(EBML_ID_SEGMENT),
        encodeEbmlSize(segmentPayloadSize, 8)
      ]);

      const initSegment = concatUint8Arrays([ebmlEl, segmentHeader, infoEl, tracksEl]);
      const totalBytes = initSegment.byteLength + clustersTotalBytes;

      return {
        initSegment,
        clusters,
        totalBytes,
        durationMs
      };
    }

    mergeToChunks(videoRaw, audioRaw) {
      return WebmTrackMerger.mergeToChunks(videoRaw, audioRaw);
    }
  }

  function mergeWebmTracks(videoRaw, audioRaw) {
    const merged = WebmTrackMerger.mergeToChunks(videoRaw, audioRaw);
    return concatUint8Arrays([merged.initSegment, ...merged.clusters]);
  }

  // --- Standard MP4 (+faststart + 500ms Interleaved moov/mdat) Flattener ---
  function parseFmp4TrackInit(initRaw, expectedHandler) {
    const bytes = toUint8Array(initRaw);
    if (bytes.byteLength < 8) return null;

    const top = parseIsoBoxes(bytes, 0, bytes.byteLength);
    const ftypBrands = [];
    const ftypBox = findBox(top, "ftyp");
    if (ftypBox && ftypBox.data.byteLength >= 4) {
      ftypBrands.push(readAscii(ftypBox.data, 0, 4));
      for (let p = 8; p + 4 <= ftypBox.data.byteLength; p += 4) {
        ftypBrands.push(readAscii(ftypBox.data, p, 4));
      }
    }

    const moov = findBox(top, "moov");
    if (!moov) return null;
    const moovKids = parseIsoBoxes(bytes, moov.dataOffset, moov.dataEnd);

    let srcMvhdTimescale = 0;
    const mvhd = findBox(moovKids, "mvhd");
    if (mvhd && mvhd.data.byteLength >= 16) {
      const mVer = mvhd.data[0];
      if (mVer === 1 && mvhd.data.byteLength >= 24) {
        srcMvhdTimescale = readUint32BE(mvhd.data, 20);
      } else if (mVer === 0) {
        srcMvhdTimescale = readUint32BE(mvhd.data, 12);
      }
    }

    const trexByTrackId = new Map();
    let firstTrex = null;
    const mvex = findBox(moovKids, "mvex");
    if (mvex) {
      const mvexKids = parseIsoBoxes(bytes, mvex.dataOffset, mvex.dataEnd);
      const trexs = findBoxes(mvexKids, "trex");
      for (let i = 0; i < trexs.length; i += 1) {
        const td = trexs[i].data;
        if (td.byteLength < 24) continue;
        const info = {
          trackId: readUint32BE(td, 4),
          defaultSampleDescriptionIndex: readUint32BE(td, 8) || 1,
          defaultSampleDuration: readUint32BE(td, 12),
          defaultSampleSize: readUint32BE(td, 16),
          defaultSampleFlags: readUint32BE(td, 20)
        };
        trexByTrackId.set(info.trackId, info);
        if (!firstTrex) firstTrex = info;
      }
    }

    const traks = findBoxes(moovKids, "trak");
    if (traks.length === 0) return null;
    const trak =
      (expectedHandler && traks.find((t) => getTrakHandlerType(t.raw) === expectedHandler)) ||
      traks[0];
    const handlerType = getTrakHandlerType(trak.raw) || expectedHandler || "vide";
    const trakKids = parseIsoBoxes(bytes, trak.dataOffset, trak.dataEnd);

    let srcTrackId = 1;
    let volume = handlerType === "soun" ? 0x0100 : 0;
    let matrix = buildMatrix();
    let widthFixed = 0;
    let heightFixed = 0;
    const tkhd = findBox(trakKids, "tkhd");
    if (tkhd && tkhd.data.byteLength >= 16) {
      const d = tkhd.data;
      const ver = d[0];
      if (ver === 1 && d.byteLength >= 96) {
        srcTrackId = readUint32BE(d, 20);
        volume = readUint16BE(d, 48);
        matrix = new Uint8Array(d.subarray(52, 88));
        widthFixed = readUint32BE(d, 88);
        heightFixed = readUint32BE(d, 92);
      } else if (ver === 0 && d.byteLength >= 84) {
        srcTrackId = readUint32BE(d, 12);
        volume = readUint16BE(d, 36);
        matrix = new Uint8Array(d.subarray(40, 76));
        widthFixed = readUint32BE(d, 76);
        heightFixed = readUint32BE(d, 80);
      }
    }

    const trex = trexByTrackId.get(srcTrackId) ||
      firstTrex || {
        trackId: srcTrackId,
        defaultSampleDescriptionIndex: 1,
        defaultSampleDuration: 0,
        defaultSampleSize: 0,
        defaultSampleFlags: 0
      };

    const elstEntries = [];
    const edts = findBox(trakKids, "edts");
    if (edts) {
      const edtsKids = parseIsoBoxes(bytes, edts.dataOffset, edts.dataEnd);
      const elst = findBox(edtsKids, "elst");
      if (elst && elst.data.byteLength >= 8) {
        const d = elst.data;
        const ver = d[0];
        const count = readUint32BE(d, 4);
        const entrySize = ver === 1 ? 20 : 12;
        let pos = 8;
        for (let i = 0; i < count && pos + entrySize <= d.byteLength; i += 1) {
          if (ver === 1) {
            elstEntries.push({
              segmentDuration: readUint64BE(d, pos),
              mediaTime: readInt64BE(d, pos + 8),
              rateInt: readInt16BE(d, pos + 16),
              rateFrac: readInt16BE(d, pos + 18)
            });
          } else {
            elstEntries.push({
              segmentDuration: readUint32BE(d, pos),
              mediaTime: readInt32BE(d, pos + 4),
              rateInt: readInt16BE(d, pos + 8),
              rateFrac: readInt16BE(d, pos + 10)
            });
          }
          pos += entrySize;
        }
      }
    }

    const mdia = findBox(trakKids, "mdia");
    if (!mdia) return null;
    const mdiaKids = parseIsoBoxes(bytes, mdia.dataOffset, mdia.dataEnd);

    let mdhdTimescale = handlerType === "soun" ? 44100 : 90000;
    let language = 0x55c4;
    const mdhd = findBox(mdiaKids, "mdhd");
    if (mdhd && mdhd.data.byteLength >= 16) {
      const d = mdhd.data;
      const ver = d[0];
      const rawTs =
        ver === 1
          ? d.byteLength >= 24
            ? readUint32BE(d, 20)
            : 0
          : readUint32BE(d, 12);
      mdhdTimescale = rawTs || (handlerType === "soun" ? 44100 : 90000);
      const rawLang =
        ver === 1 && d.byteLength >= 34
          ? readUint16BE(d, 32)
          : d.byteLength >= 22
            ? readUint16BE(d, 20)
            : 0x55c4;
      language = rawLang || 0x55c4;
    }

    const hdlr = findBox(mdiaKids, "hdlr");
    const hdlrRaw = hdlr
      ? new Uint8Array(hdlr.raw)
      : buildHdlrBox(handlerType, handlerType === "soun" ? "SoundHandler" : "VideoHandler");

    const minf = findBox(mdiaKids, "minf");
    if (!minf) return null;
    const minfKids = parseIsoBoxes(bytes, minf.dataOffset, minf.dataEnd);

    const vmhd = findBox(minfKids, "vmhd");
    const smhd = findBox(minfKids, "smhd");
    const mediaHeaderRaw =
      handlerType === "soun"
        ? smhd
          ? new Uint8Array(smhd.raw)
          : makeFullBox("smhd", 0, 0, new Uint8Array(4))
        : vmhd
          ? new Uint8Array(vmhd.raw)
          : makeFullBox("vmhd", 0, 1, new Uint8Array(8));

    let dinfRaw = buildDinfBox();
    const dinf = findBox(minfKids, "dinf");
    if (dinf) {
      const dinfKids = parseIsoBoxes(bytes, dinf.dataOffset, dinf.dataEnd);
      const dref = findBox(dinfKids, "dref");
      if (dref && dref.data.byteLength >= 8 && readUint32BE(dref.data, 4) >= 1) {
        dinfRaw = new Uint8Array(dinf.raw);
      }
    }

    const stbl = findBox(minfKids, "stbl");
    if (!stbl) return null;
    const stblKids = parseIsoBoxes(bytes, stbl.dataOffset, stbl.dataEnd);
    const stsd = findBox(stblKids, "stsd");
    if (!stsd || stsd.raw.byteLength < 16) return null;
    const stsdRaw = new Uint8Array(stsd.raw);

    const stsdEntries = parseIsoBoxes(stsdRaw, stsd.headerSize + 8, stsdRaw.byteLength);
    const entryBox = stsdEntries[0] || null;
    const codecFourCC = entryBox ? entryBox.type : "";
    if (
      handlerType === "vide" &&
      widthFixed === 0 &&
      heightFixed === 0 &&
      entryBox &&
      entryBox.data.byteLength >= 28
    ) {
      const w = readUint16BE(entryBox.data, 24);
      const h = readUint16BE(entryBox.data, 26);
      if (w > 0 && h > 0) {
        widthFixed = (w << 16) >>> 0;
        heightFixed = (h << 16) >>> 0;
      }
    }

    return {
      handlerType,
      srcTrackId,
      srcMvhdTimescale,
      mdhdTimescale,
      language,
      volume,
      matrix,
      widthFixed,
      heightFixed,
      trex,
      elstEntries,
      hdlrRaw,
      mediaHeaderRaw,
      dinfRaw,
      stsdRaw,
      codecFourCC,
      ftypBrands
    };
  }

  function parseFmp4TrackSamples(fragments, trackInit) {
    const samples = [];
    const isAudio = trackInit.handlerType === "soun";
    let firstTfdt = null;
    let runningDts = 0;

    if (!Array.isArray(fragments)) {
      return { samples, firstTfdt, totalMediaDuration: 0 };
    }

    for (let fi = 0; fi < fragments.length; fi += 1) {
      const fragBytes = toUint8Array(fragments[fi]);
      if (fragBytes.byteLength < 8) continue;

      const topBoxes = parseIsoBoxes(fragBytes, 0, fragBytes.byteLength);
      for (let bi = 0; bi < topBoxes.length; bi += 1) {
        if (topBoxes[bi].type !== "moof") continue;
        const moof = topBoxes[bi];

        let mdatBox = null;
        for (let k = bi + 1; k < topBoxes.length; k += 1) {
          if (topBoxes[k].type === "moof") break;
          if (topBoxes[k].type === "mdat") {
            mdatBox = topBoxes[k];
            break;
          }
        }

        const moofKids = parseIsoBoxes(fragBytes, moof.dataOffset, moof.dataEnd);
        const trafs = findBoxes(moofKids, "traf");
        let prevTrafEnd = moof.offset;

        for (let trafIdx = 0; trafIdx < trafs.length; trafIdx += 1) {
          const traf = trafs[trafIdx];
          const trafKids = parseIsoBoxes(fragBytes, traf.dataOffset, traf.dataEnd);
          const tfhd = findBox(trafKids, "tfhd");
          if (!tfhd || tfhd.data.byteLength < 8) continue;

          const td = tfhd.data;
          const tfhdFlags = (td[1] << 16) | (td[2] << 8) | td[3];
          const tfhdTrackId = readUint32BE(td, 4);

          if (trafs.length > 1 && tfhdTrackId !== trackInit.srcTrackId) {
            continue;
          }

          let pos = 8;
          let baseDataOffset = null;
          let sampleDescIdx = trackInit.trex.defaultSampleDescriptionIndex || 1;
          let defDuration = trackInit.trex.defaultSampleDuration || 0;
          let defSize = trackInit.trex.defaultSampleSize || 0;
          let defFlags = trackInit.trex.defaultSampleFlags || 0;

          if ((tfhdFlags & 0x01) && pos + 8 <= td.byteLength) {
            baseDataOffset = readUint64BE(td, pos);
            pos += 8;
          }
          if ((tfhdFlags & 0x02) && pos + 4 <= td.byteLength) {
            sampleDescIdx = readUint32BE(td, pos) || 1;
            pos += 4;
          }
          if ((tfhdFlags & 0x08) && pos + 4 <= td.byteLength) {
            defDuration = readUint32BE(td, pos);
            pos += 4;
          }
          if ((tfhdFlags & 0x10) && pos + 4 <= td.byteLength) {
            defSize = readUint32BE(td, pos);
            pos += 4;
          }
          if ((tfhdFlags & 0x20) && pos + 4 <= td.byteLength) {
            defFlags = readUint32BE(td, pos);
            pos += 4;
          }

          let trafBaseOffset;
          if (tfhdFlags & 0x01) {
            trafBaseOffset =
              baseDataOffset !== null &&
              baseDataOffset >= 0 &&
              baseDataOffset < fragBytes.byteLength
                ? baseDataOffset
                : moof.offset;
          } else if ((tfhdFlags & 0x020000) || trafIdx === 0) {
            trafBaseOffset = moof.offset;
          } else {
            trafBaseOffset = prevTrafEnd;
          }

          const tfdt = findBox(trafKids, "tfdt");
          let hasTfdt = false;
          let fragBaseDts = runningDts;
          if (tfdt && tfdt.data.byteLength >= 8) {
            const tfdtVer = tfdt.data[0];
            if (tfdtVer === 1 && tfdt.data.byteLength >= 12) {
              fragBaseDts = readUint64BE(tfdt.data, 4);
              hasTfdt = true;
            } else if (tfdtVer === 0) {
              fragBaseDts = readUint32BE(tfdt.data, 4);
              hasTfdt = true;
            }
          }

          if (hasTfdt && firstTfdt === null) {
            firstTfdt = fragBaseDts;
          }

          if (samples.length > 0 && hasTfdt) {
            const prev = samples[samples.length - 1];
            const gap = fragBaseDts - (prev.rawDts + prev.duration);
            if (gap > 0 && gap <= 10 * trackInit.mdhdTimescale) {
              prev.duration += gap;
            }
          }

          let curRawDts = hasTfdt ? fragBaseDts : runningDts;
          let dataCursor = mdatBox ? mdatBox.dataOffset : moof.dataEnd;

          const truns = findBoxes(trafKids, "trun");
          for (let ri = 0; ri < truns.length; ri += 1) {
            const trun = truns[ri];
            const rd = trun.data;
            if (rd.byteLength < 8) continue;

            const trunVer = rd[0];
            const trunFlags = (rd[1] << 16) | (rd[2] << 8) | rd[3];
            const sampleCount = readUint32BE(rd, 4);
            let tPos = 8;
            let dataOffset = null;
            let firstSampleFlags = 0;

            if ((trunFlags & 0x01) && tPos + 4 <= rd.byteLength) {
              dataOffset = readInt32BE(rd, tPos);
              tPos += 4;
            }
            if ((trunFlags & 0x04) && tPos + 4 <= rd.byteLength) {
              firstSampleFlags = readUint32BE(rd, tPos);
              tPos += 4;
            }

            if (dataOffset !== null) {
              let cand = trafBaseOffset + dataOffset;
              if (mdatBox && (cand < mdatBox.dataOffset || cand > mdatBox.dataEnd)) {
                cand = mdatBox.dataOffset;
              }
              dataCursor = cand;
            }

            for (let s = 0; s < sampleCount; s += 1) {
              let dur = defDuration;
              let size = defSize;
              let sFlags = defFlags;
              let ctsOffset = 0;

              if (trunFlags & 0x100) {
                if (tPos + 4 > rd.byteLength) break;
                dur = readUint32BE(rd, tPos);
                tPos += 4;
              }
              if (trunFlags & 0x200) {
                if (tPos + 4 > rd.byteLength) break;
                size = readUint32BE(rd, tPos);
                tPos += 4;
              }
              if (trunFlags & 0x400) {
                if (tPos + 4 > rd.byteLength) break;
                sFlags = readUint32BE(rd, tPos);
                tPos += 4;
              }
              if (trunFlags & 0x800) {
                if (tPos + 4 > rd.byteLength) break;
                ctsOffset = trunVer === 0 ? readUint32BE(rd, tPos) : readInt32BE(rd, tPos);
                tPos += 4;
              }

              const effFlags =
                s === 0 && (trunFlags & 0x04)
                  ? firstSampleFlags
                  : trunFlags & 0x400
                    ? sFlags
                    : defFlags;

              if (size === 0 && sampleCount === 1 && mdatBox && mdatBox.dataEnd > dataCursor) {
                size = mdatBox.dataEnd - dataCursor;
              }
              if (dur === 0) {
                dur = isAudio ? 1024 : Math.max(1, Math.round(trackInit.mdhdTimescale / 30));
              }
              if (size <= 0 || dataCursor < 0 || dataCursor + size > fragBytes.byteLength) {
                break;
              }

              let isSync;
              if (isAudio) {
                isSync = true;
              } else if (effFlags !== 0) {
                isSync = ((effFlags >>> 16) & 1) === 0 && ((effFlags >>> 24) & 0x03) !== 1;
              } else {
                isSync = s === 0;
              }

              samples.push({
                fragBytes,
                offset: dataCursor,
                size,
                duration: dur,
                ctsOffset,
                isSync,
                sampleDescIdx,
                rawDts: curRawDts,
                normDts: 0
              });
              dataCursor += size;
              curRawDts += dur;
            }
          }

          runningDts = curRawDts;
          prevTrafEnd = dataCursor;
        }
      }
    }

    let totalMediaDuration = 0;
    for (let i = 0; i < samples.length; i += 1) {
      samples[i].normDts = totalMediaDuration;
      totalMediaDuration += samples[i].duration;
    }

    return { samples, firstTfdt, totalMediaDuration };
  }

  function buildStandardMvhdBox(timescale, duration, nextTrackId) {
    if (duration > 0xffffffff) {
      const buf = new Uint8Array(108);
      writeUint32BE(buf, 16, timescale);
      writeUint64BE(buf, 20, duration);
      writeUint32BE(buf, 28, 0x00010000);
      writeUint16BE(buf, 32, 0x0100);
      buf.set(buildMatrix(), 44);
      writeUint32BE(buf, 104, nextTrackId);
      return makeFullBox("mvhd", 1, 0, buf);
    }
    const buf = new Uint8Array(96);
    writeUint32BE(buf, 8, timescale);
    writeUint32BE(buf, 12, duration);
    writeUint32BE(buf, 16, 0x00010000);
    writeUint16BE(buf, 20, 0x0100);
    buf.set(buildMatrix(), 32);
    writeUint32BE(buf, 92, nextTrackId);
    return makeFullBox("mvhd", 0, 0, buf);
  }

  function buildStandardTkhdBox(trackId, duration, init) {
    const matrix = init.matrix && init.matrix.byteLength === 36 ? init.matrix : buildMatrix();
    if (duration > 0xffffffff) {
      const buf = new Uint8Array(92);
      writeUint32BE(buf, 16, trackId);
      writeUint64BE(buf, 24, duration);
      writeUint16BE(buf, 44, init.volume || 0);
      buf.set(matrix, 48);
      writeUint32BE(buf, 84, init.widthFixed || 0);
      writeUint32BE(buf, 88, init.heightFixed || 0);
      return makeFullBox("tkhd", 1, 0x000003, buf);
    }
    const buf = new Uint8Array(80);
    writeUint32BE(buf, 8, trackId);
    writeUint32BE(buf, 16, duration);
    writeUint16BE(buf, 32, init.volume || 0);
    buf.set(matrix, 36);
    writeUint32BE(buf, 72, init.widthFixed || 0);
    writeUint32BE(buf, 76, init.heightFixed || 0);
    return makeFullBox("tkhd", 0, 0x000003, buf);
  }

  function buildStandardMdhdBox(timescale, duration, language) {
    if (duration > 0xffffffff) {
      const buf = new Uint8Array(32);
      writeUint32BE(buf, 16, timescale);
      writeUint64BE(buf, 20, duration);
      writeUint16BE(buf, 28, language || 0x55c4);
      return makeFullBox("mdhd", 1, 0, buf);
    }
    const buf = new Uint8Array(20);
    writeUint32BE(buf, 8, timescale);
    writeUint32BE(buf, 12, duration);
    writeUint16BE(buf, 16, language || 0x55c4);
    return makeFullBox("mdhd", 0, 0, buf);
  }

  function buildStandardEdtsBox(entries) {
    if (!entries || entries.length === 0) return null;
    const useV1 = entries.some(
      (e) =>
        e.segmentDuration > 0xffffffff ||
        e.mediaTime > 0x7fffffff ||
        e.mediaTime < -0x80000000
    );
    const entrySize = useV1 ? 20 : 12;
    const payload = new Uint8Array(4 + entries.length * entrySize);
    writeUint32BE(payload, 0, entries.length);
    let pos = 4;
    for (let i = 0; i < entries.length; i += 1) {
      const e = entries[i];
      if (useV1) {
        writeUint64BE(payload, pos, e.segmentDuration);
        writeInt64BE(payload, pos + 8, e.mediaTime);
        writeInt16BE(payload, pos + 16, e.rateInt != null ? e.rateInt : 1);
        writeInt16BE(payload, pos + 18, e.rateFrac != null ? e.rateFrac : 0);
      } else {
        writeUint32BE(payload, pos, e.segmentDuration);
        writeInt32BE(payload, pos + 4, e.mediaTime);
        writeInt16BE(payload, pos + 8, e.rateInt != null ? e.rateInt : 1);
        writeInt16BE(payload, pos + 10, e.rateFrac != null ? e.rateFrac : 0);
      }
      pos += entrySize;
    }
    return makeBox("edts", makeFullBox("elst", useV1 ? 1 : 0, 0, payload));
  }

  function buildSttsBox(samples) {
    const runs = [];
    for (let i = 0; i < samples.length; i += 1) {
      const delta = samples[i].duration;
      if (runs.length > 0 && runs[runs.length - 1].delta === delta) {
        runs[runs.length - 1].count += 1;
      } else {
        runs.push({ count: 1, delta });
      }
    }
    const buf = new Uint8Array(4 + runs.length * 8);
    writeUint32BE(buf, 0, runs.length);
    let pos = 4;
    for (let i = 0; i < runs.length; i += 1) {
      writeUint32BE(buf, pos, runs[i].count);
      writeUint32BE(buf, pos + 4, runs[i].delta);
      pos += 8;
    }
    return makeFullBox("stts", 0, 0, buf);
  }

  function buildCttsBox(samples) {
    let hasNonZero = false;
    let hasNegative = false;
    for (let i = 0; i < samples.length; i += 1) {
      const c = samples[i].ctsOffset || 0;
      if (c !== 0) hasNonZero = true;
      if (c < 0) hasNegative = true;
    }
    if (!hasNonZero) return null;

    const runs = [];
    for (let i = 0; i < samples.length; i += 1) {
      const offset = samples[i].ctsOffset || 0;
      if (runs.length > 0 && runs[runs.length - 1].offset === offset) {
        runs[runs.length - 1].count += 1;
      } else {
        runs.push({ count: 1, offset });
      }
    }
    const buf = new Uint8Array(4 + runs.length * 8);
    writeUint32BE(buf, 0, runs.length);
    let pos = 4;
    for (let i = 0; i < runs.length; i += 1) {
      writeUint32BE(buf, pos, runs[i].count);
      if (hasNegative) {
        writeInt32BE(buf, pos + 4, runs[i].offset);
      } else {
        writeUint32BE(buf, pos + 4, runs[i].offset);
      }
      pos += 8;
    }
    return makeFullBox("ctts", hasNegative ? 1 : 0, 0, buf);
  }

  function buildStssBox(samples) {
    const syncIndices = [];
    for (let i = 0; i < samples.length; i += 1) {
      if (samples[i].isSync) {
        syncIndices.push(i + 1);
      }
    }
    if (syncIndices.length === 0 && samples.length > 0) {
      syncIndices.push(1);
    }
    const buf = new Uint8Array(4 + syncIndices.length * 4);
    writeUint32BE(buf, 0, syncIndices.length);
    for (let i = 0; i < syncIndices.length; i += 1) {
      writeUint32BE(buf, 4 + i * 4, syncIndices[i]);
    }
    return makeFullBox("stss", 0, 0, buf);
  }

  function buildStscBox(chunks) {
    const entries = [];
    for (let i = 0; i < chunks.length; i += 1) {
      const spc = chunks[i].sampleCount;
      const sdi = chunks[i].sampleDescIdx || 1;
      const prev = entries.length > 0 ? entries[entries.length - 1] : null;
      if (!prev || prev.spc !== spc || prev.sdi !== sdi) {
        entries.push({ firstChunk: i + 1, spc, sdi });
      }
    }
    const buf = new Uint8Array(4 + entries.length * 12);
    writeUint32BE(buf, 0, entries.length);
    let pos = 4;
    for (let i = 0; i < entries.length; i += 1) {
      writeUint32BE(buf, pos, entries[i].firstChunk);
      writeUint32BE(buf, pos + 4, entries[i].spc);
      writeUint32BE(buf, pos + 8, entries[i].sdi);
      pos += 12;
    }
    return makeFullBox("stsc", 0, 0, buf);
  }

  function buildStszBox(samples) {
    const buf = new Uint8Array(8 + samples.length * 4);
    writeUint32BE(buf, 0, 0); // sample_size = 0 (variable)
    writeUint32BE(buf, 4, samples.length);
    for (let i = 0; i < samples.length; i += 1) {
      writeUint32BE(buf, 8 + i * 4, samples[i].size);
    }
    return makeFullBox("stsz", 0, 0, buf);
  }

  function buildChunkOffsetPlaceholderBox(chunkCount, useCo64) {
    const buf = new Uint8Array(4 + chunkCount * (useCo64 ? 8 : 4));
    writeUint32BE(buf, 0, chunkCount);
    return makeFullBox(useCo64 ? "co64" : "stco", 0, 0, buf);
  }

  function buildStandardMoovBox(tracks, outMvhdTimescale, movieMvhdDuration, useCo64) {
    const mvhdBox = buildStandardMvhdBox(outMvhdTimescale, movieMvhdDuration, tracks.length + 1);
    const trakBoxes = [];

    for (let i = 0; i < tracks.length; i += 1) {
      const tr = tracks[i];
      const outTrackId = i + 1;
      const tkhdBox = buildStandardTkhdBox(outTrackId, tr.trackMvhdDuration, tr.init);
      const edtsBox = buildStandardEdtsBox(tr.elstOut);
      const mdhdBox = buildStandardMdhdBox(
        tr.init.mdhdTimescale,
        tr.totalMediaDuration,
        tr.init.language
      );

      const stblChildren = [tr.init.stsdRaw, buildSttsBox(tr.samples)];
      const cttsBox = buildCttsBox(tr.samples);
      if (cttsBox) stblChildren.push(cttsBox);
      if (tr.init.handlerType === "vide") {
        stblChildren.push(buildStssBox(tr.samples));
      }
      stblChildren.push(
        buildStscBox(tr.chunks),
        buildStszBox(tr.samples),
        buildChunkOffsetPlaceholderBox(tr.chunks.length, useCo64)
      );

      const stblBox = makeBox("stbl", ...stblChildren);
      const minfBox = makeBox("minf", tr.init.mediaHeaderRaw, tr.init.dinfRaw, stblBox);
      const mdiaBox = makeBox("mdia", mdhdBox, tr.init.hdlrRaw, minfBox);
      const trakChildren = edtsBox ? [tkhdBox, edtsBox, mdiaBox] : [tkhdBox, mdiaBox];
      trakBoxes.push(makeBox("trak", ...trakChildren));
    }

    return makeBox("moov", mvhdBox, ...trakBoxes);
  }

  function patchStandardMoovChunkOffsets(moovBytes, tracks, baseDataStart, useCo64) {
    const moovKids = parseIsoBoxes(moovBytes, 8, moovBytes.byteLength);
    const trakBoxes = findBoxes(moovKids, "trak");
    const tableType = useCo64 ? "co64" : "stco";

    for (let tIdx = 0; tIdx < tracks.length && tIdx < trakBoxes.length; tIdx += 1) {
      const trak = trakBoxes[tIdx];
      const mdia = findBox(parseIsoBoxes(moovBytes, trak.dataOffset, trak.dataEnd), "mdia");
      if (!mdia) continue;
      const minf = findBox(parseIsoBoxes(moovBytes, mdia.dataOffset, mdia.dataEnd), "minf");
      if (!minf) continue;
      const stbl = findBox(parseIsoBoxes(moovBytes, minf.dataOffset, minf.dataEnd), "stbl");
      if (!stbl) continue;
      const tableBox = findBox(parseIsoBoxes(moovBytes, stbl.dataOffset, stbl.dataEnd), tableType);
      if (!tableBox) continue;

      const chunks = tracks[tIdx].chunks;
      const entriesStart = tableBox.dataOffset + 8;
      for (let c = 0; c < chunks.length; c += 1) {
        const absOffset = baseDataStart + chunks[c].relOffset;
        if (useCo64) {
          writeUint64BE(moovBytes, entriesStart + c * 8, absOffset);
        } else {
          writeUint32BE(moovBytes, entriesStart + c * 4, absOffset);
        }
      }
    }
  }

  function planStandardMp4FromFmp4Tracks(options = {}) {
    const {
      videoInit = null,
      videoFragments = [],
      audioInit = null,
      audioFragments = [],
      interleaveWindowMs = 500
    } = options || {};

    const tracks = [];

    if (videoInit && Array.isArray(videoFragments) && videoFragments.length > 0) {
      const vInit = parseFmp4TrackInit(videoInit, "vide");
      if (!vInit) return null;
      const vParsed = parseFmp4TrackSamples(videoFragments, vInit);
      if (vParsed.samples.length === 0) return null;
      tracks.push({
        init: vInit,
        samples: vParsed.samples,
        firstTfdt: vParsed.firstTfdt,
        totalMediaDuration: vParsed.totalMediaDuration,
        leadInSec: 0,
        chunks: [],
        trackMvhdDuration: 0,
        elstOut: null
      });
    }

    if (audioInit && Array.isArray(audioFragments) && audioFragments.length > 0) {
      const aInit = parseFmp4TrackInit(audioInit, "soun");
      if (!aInit) return null;
      const aParsed = parseFmp4TrackSamples(audioFragments, aInit);
      if (aParsed.samples.length === 0) return null;
      tracks.push({
        init: aInit,
        samples: aParsed.samples,
        firstTfdt: aParsed.firstTfdt,
        totalMediaDuration: aParsed.totalMediaDuration,
        leadInSec: 0,
        chunks: [],
        trackMvhdDuration: 0,
        elstOut: null
      });
    }

    if (tracks.length === 0) return null;

    // Mid-stream lead-in alignment for dual-track streams
    if (
      tracks.length === 2 &&
      tracks[0].firstTfdt !== null &&
      tracks[1].firstTfdt !== null
    ) {
      const tV = tracks[0].firstTfdt / tracks[0].init.mdhdTimescale;
      const tA = tracks[1].firstTfdt / tracks[1].init.mdhdTimescale;
      const diff = Math.abs(tV - tA);
      if (diff > 0.001 && diff < 30) {
        const minT = Math.min(tV, tA);
        tracks[0].leadInSec = tV - minT;
        tracks[1].leadInSec = tA - minT;
      }
    }

    // 500ms chunking & zero-copy contiguous span coalescing
    const safeWindowMs =
      typeof interleaveWindowMs === "number" && Number.isFinite(interleaveWindowMs) && interleaveWindowMs > 0
        ? interleaveWindowMs
        : 500;

    const allChunks = [];
    for (let tIdx = 0; tIdx < tracks.length; tIdx += 1) {
      const tr = tracks[tIdx];
      const windowTicks = Math.max(1, Math.round((safeWindowMs / 1000) * tr.init.mdhdTimescale));
      let curChunk = null;

      for (let i = 0; i < tr.samples.length; i += 1) {
        const s = tr.samples[i];
        const needNewChunk =
          !curChunk ||
          s.sampleDescIdx !== curChunk.sampleDescIdx ||
          s.normDts - curChunk.firstNormDts >= windowTicks;

        if (needNewChunk) {
          curChunk = {
            firstNormDts: s.normDts,
            startTimeSec: tr.leadInSec + s.normDts / tr.init.mdhdTimescale,
            sampleDescIdx: s.sampleDescIdx,
            sampleCount: 0,
            byteLength: 0,
            relOffset: 0,
            spans: []
          };
          const trackChunkIdx = tr.chunks.length;
          tr.chunks.push(curChunk);
          allChunks.push({ tIdx, trackChunkIdx, chunk: curChunk });
        }

        const spans = curChunk.spans;
        const lastSpan = spans.length > 0 ? spans[spans.length - 1] : null;
        if (lastSpan && lastSpan.fragBytes === s.fragBytes && lastSpan.end === s.offset) {
          lastSpan.end += s.size;
        } else {
          spans.push({ fragBytes: s.fragBytes, start: s.offset, end: s.offset + s.size });
        }
        curChunk.sampleCount += 1;
        curChunk.byteLength += s.size;
      }
    }

    // Interleave chunks by ascending startTimeSec (Video precedes Audio on tie)
    allChunks.sort((a, b) => {
      if (a.chunk.startTimeSec !== b.chunk.startTimeSec) {
        return a.chunk.startTimeSec - b.chunk.startTimeSec;
      }
      if (a.tIdx !== b.tIdx) {
        return a.tIdx - b.tIdx;
      }
      return a.trackChunkIdx - b.trackChunkIdx;
    });

    const payloadSpans = [];
    let mdatPayloadSize = 0;
    for (let i = 0; i < allChunks.length; i += 1) {
      const ch = allChunks[i].chunk;
      ch.relOffset = mdatPayloadSize;
      for (let j = 0; j < ch.spans.length; j += 1) {
        const sp = ch.spans[j];
        payloadSpans.push(sp.fragBytes.subarray(sp.start, sp.end));
      }
      mdatPayloadSize += ch.byteLength;
    }

    // Build ftyp box
    const compatBrands = ["isom", "iso2", "avc1", "mp41"];
    const extraBrandCandidates = new Set(["hev1", "hvc1", "av01"]);
    for (let i = 0; i < tracks.length; i += 1) {
      const tr = tracks[i];
      if (extraBrandCandidates.has(tr.init.codecFourCC) && !compatBrands.includes(tr.init.codecFourCC)) {
        compatBrands.push(tr.init.codecFourCC);
      }
      for (let b = 0; b < tr.init.ftypBrands.length; b += 1) {
        const br = tr.init.ftypBrands[b];
        if (extraBrandCandidates.has(br) && !compatBrands.includes(br)) {
          compatBrands.push(br);
        }
      }
    }
    const ftypBytes = makeBox(
      "ftyp",
      asciiBytes("isom"),
      new Uint8Array([0x00, 0x00, 0x02, 0x00]),
      ...compatBrands.map(asciiBytes)
    );

    // Compute movie & track durations + edts/elst
    const primary = tracks[0];
    const outMvhdTimescale =
      primary.init.srcMvhdTimescale > 0
        ? primary.init.srcMvhdTimescale
        : primary.init.mdhdTimescale;

    let movieMvhdDuration = 0;
    for (let i = 0; i < tracks.length; i += 1) {
      const tr = tracks[i];
      const leadInMvhd = Math.round(tr.leadInSec * outMvhdTimescale);
      const mediaMvhdDuration = Math.round(
        (tr.totalMediaDuration * outMvhdTimescale) / tr.init.mdhdTimescale
      );
      tr.trackMvhdDuration = leadInMvhd + mediaMvhdDuration;
      if (tr.trackMvhdDuration > movieMvhdDuration) {
        movieMvhdDuration = tr.trackMvhdDuration;
      }

      const playableMvhd = Math.max(1, mediaMvhdDuration);
      const srcElstScale =
        tr.init.srcMvhdTimescale > 0
          ? tr.init.srcMvhdTimescale
          : tr.init.mdhdTimescale || 1000;
      const firstCts = tr.samples[0].ctsOffset || 0;

      if (
        tr.init.elstEntries.length > 0 &&
        (tr.firstTfdt === 0 || tr.firstTfdt === null) &&
        leadInMvhd === 0
      ) {
        tr.elstOut = tr.init.elstEntries.map((e) => {
          let segDur =
            e.segmentDuration > 0
              ? Math.round((e.segmentDuration * outMvhdTimescale) / srcElstScale)
              : 0;
          if (segDur === 0 || segDur > tr.trackMvhdDuration) {
            segDur = playableMvhd;
          }
          return {
            segmentDuration: segDur,
            mediaTime: e.mediaTime,
            rateInt: e.rateInt != null ? e.rateInt : 1,
            rateFrac: e.rateFrac != null ? e.rateFrac : 0
          };
        });
      } else {
        const elstOut = [];
        if (leadInMvhd > 0) {
          elstOut.push({
            segmentDuration: leadInMvhd,
            mediaTime: -1,
            rateInt: 1,
            rateFrac: 0
          });
        }
        const startMediaTime = tr.init.handlerType === "vide" && firstCts > 0 ? firstCts : 0;
        if (leadInMvhd > 0 || startMediaTime > 0) {
          elstOut.push({
            segmentDuration: playableMvhd,
            mediaTime: startMediaTime,
            rateInt: 1,
            rateFrac: 0
          });
        }
        tr.elstOut = elstOut.length > 0 ? elstOut : null;
      }
    }

    // Build mdat header (8B or 16B extended)
    let mdatHeaderBytes;
    if (8 + mdatPayloadSize > 0xffffffff) {
      mdatHeaderBytes = new Uint8Array(16);
      writeUint32BE(mdatHeaderBytes, 0, 1);
      mdatHeaderBytes.set(asciiBytes("mdat"), 4);
      writeUint64BE(mdatHeaderBytes, 8, 16 + mdatPayloadSize);
    } else {
      mdatHeaderBytes = new Uint8Array(8);
      writeUint32BE(mdatHeaderBytes, 0, 8 + mdatPayloadSize);
      mdatHeaderBytes.set(asciiBytes("mdat"), 4);
    }

    // Assemble moov (+faststart before mdat) & upgrade stco -> co64 if needed
    let useCo64 = false;
    let moovBytes = buildStandardMoovBox(tracks, outMvhdTimescale, movieMvhdDuration, false);
    let baseDataStart = ftypBytes.byteLength + moovBytes.byteLength + mdatHeaderBytes.byteLength;
    const maxRelOffset = allChunks.length > 0 ? allChunks[allChunks.length - 1].chunk.relOffset : 0;

    if (baseDataStart + maxRelOffset > 0xffffffff) {
      useCo64 = true;
      moovBytes = buildStandardMoovBox(tracks, outMvhdTimescale, movieMvhdDuration, true);
      baseDataStart = ftypBytes.byteLength + moovBytes.byteLength + mdatHeaderBytes.byteLength;
    }

    patchStandardMoovChunkOffsets(moovBytes, tracks, baseDataStart, useCo64);

    return {
      ftypBytes,
      moovBytes,
      mdatHeaderBytes,
      payloadSpans,
      totalBytes: baseDataStart + mdatPayloadSize,
      mdatPayloadSize,
      durationSec: outMvhdTimescale > 0 ? movieMvhdDuration / outMvhdTimescale : 0,
      useCo64,
      trackCount: tracks.length
    };
  }

  function flattenFmp4TracksToStandardMp4(options) {
    const plan = planStandardMp4FromFmp4Tracks(options);
    if (!plan) return null;
    return concatUint8Arrays([
      plan.ftypBytes,
      plan.moovBytes,
      plan.mdatHeaderBytes,
      ...plan.payloadSpans
    ]);
  }

  globalObj.MediaSieveMuxer = Object.freeze({
    isMpegTs,
    isIsoBmff,
    isWebm,
    parseIsoBoxes,
    extractIsoInitAndFragments,
    concatUint8Arrays,
    MpegTsTransmuxer,
    Fmp4TrackMerger,
    mergeFmp4Init,
    patchFragmentTrackId,
    WebmTrackMerger,
    parseWebmTrackStream,
    mergeWebmTracks,
    planStandardMp4FromFmp4Tracks,
    flattenFmp4TracksToStandardMp4
  });
})(typeof globalThis !== "undefined" ? globalThis : self);
