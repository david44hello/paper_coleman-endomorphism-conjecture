# Cryptographic Timestamp Proof — paper_coleman-endomorphism-conjecture (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_coleman-endomorphism-conjecture (v4)`
- **Proof Package Generated:** `2026-12-23 22:40:22 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `933d0a7caf31791b06421a61ccb9e7593c158cd67f5de23b7a873745b1c27f7c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 22:40:21 UTC** (signed by DigiCert, serial `0xE763D04667B143CAD8B5E354853BCB5D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 22:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `goel_coleman_cube_v4_frozen.pdf` | 714,988 | `d4f357d624859fb41da24e414b933e0595b4a47041fcdc5edcb86add9718cff9` |
| `goel_coleman_cube_v4_source.zip` | 29,184 | `6c1df99aa89b8229c7e10d21c6aec6bed98f3e7957e6772e4c5bcc9d469a449e` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `933d0a7caf31791b06421a61ccb9e7593c158cd67f5de23b7a873745b1c27f7c`) at **`2026-12-23 22:40:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `goel_coleman_cube_v4_frozen.pdf.tsr` certifies `goel_coleman_cube_v4_frozen.pdf` (SHA-256 `d4f357d624859fb41da24e414b933e0595b4a47041fcdc5edcb86add9718cff9`) at **`2026-12-23 22:40:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `933d0a7caf31791b06421a61ccb9e7593c158cd67f5de23b7a873745b1c27f7c`) — **Pending Bitcoin confirmation — submitted 2026-12-23 22:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `goel_coleman_cube_v4_frozen.pdf.ots` certifies `goel_coleman_cube_v4_frozen.pdf` (SHA-256 `d4f357d624859fb41da24e414b933e0595b4a47041fcdc5edcb86add9718cff9`) — **Pending Bitcoin confirmation — submitted 2026-12-23 22:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25583029
- **GitHub:** https://github.com/david44hello/paper_coleman-endomorphism-conjecture/tree/v4
- **Wayback Machine** (`https://zenodo.org/records/25583029`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_coleman-endomorphism-conjecture/tree/v4`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_coleman-endomorphism-conjecture`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_coleman-endomorphism-conjecture (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `goel_coleman_cube_v4_frozen.pdf` and `goel_coleman_cube_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
