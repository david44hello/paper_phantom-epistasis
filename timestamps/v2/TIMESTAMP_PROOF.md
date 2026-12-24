# Cryptographic Timestamp Proof — paper_phantom-epistasis (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_phantom-epistasis (v2)`
- **Proof Package Generated:** `2026-12-24 06:06:26 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `2e1f563c9921f127013f5ce680f2c1878f991c12688fa26c76dc142af073d893`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 06:06:20 UTC** (signed by DigiCert, serial `0x56C5D55E6BE857439BB41CF590354D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 06:06 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `phantom_epistasis_v2.pdf` | 1,042,646 | `bbd2290ca35ca10e574dfdebbe3609716c6aa1f323e869f4a4ded2b5362691d6` |
| `phantom_epistasis_v2.tex` | 112,583 | `2efdc79f963ab0eadf74e605e1a442699933f04b87414e3763cc8452bd414068` |
| `phantom_epistasis_v2_source.zip` | 214,976 | `ecfd034eb91f9d69ee1e4f0119368d594044c77c050b2a75393b3ee844aa8d26` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `2e1f563c9921f127013f5ce680f2c1878f991c12688fa26c76dc142af073d893`) at **`2026-12-24 06:06:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `phantom_epistasis_v2.pdf.tsr` certifies `phantom_epistasis_v2.pdf` (SHA-256 `bbd2290ca35ca10e574dfdebbe3609716c6aa1f323e869f4a4ded2b5362691d6`) at **`2026-12-24 06:06:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `2e1f563c9921f127013f5ce680f2c1878f991c12688fa26c76dc142af073d893`) — **Pending Bitcoin confirmation — submitted 2026-12-24 06:06 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `phantom_epistasis_v2.pdf.ots` certifies `phantom_epistasis_v2.pdf` (SHA-256 `bbd2290ca35ca10e574dfdebbe3609716c6aa1f323e869f4a4ded2b5362691d6`) — **Pending Bitcoin confirmation — submitted 2026-12-24 06:06 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25457064
- **GitHub:** https://github.com/david44hello/paper_phantom-epistasis/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25457064`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_phantom-epistasis/tree/v2`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_phantom-epistasis`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_phantom-epistasis (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `phantom_epistasis_v2.pdf` and `phantom_epistasis_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
