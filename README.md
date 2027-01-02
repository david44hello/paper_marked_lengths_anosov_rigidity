# Burns–Katok (1985) Conjecture Holds Under Global 1/5-Pinching in Dimensions 4–7

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2027-01-01)  
**Permanent record:** https://mathpreprints.org/KFHJW.RJZTK  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25856008  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25821088

## Abstract

Let M and N be smooth closed connected Riemannian manifolds of common dimension n ≥ 3 with a fundamental-group isomorphism preserving least lengths in corresponding nontrivial free homotopy classes (including iterates). If M has Anosov geodesic flow and N has no conjugate points, we prove that N also has Anosov geodesic flow, that M and N have equal volumes, and that a smooth strict contact time conjugacy of unit geodesic flows realizes the marking, without assuming Green-bundle continuity. This settles new cases of the Burns–Katok (1985) conjecture and the geodesic flow conjugacy problem. In dimension three, marked isometry follows whenever one manifold has Anosov flow and the other has nonpositive curvature, or one has both and the other has no conjugate points; a C¹ time conjugacy with one nonpositive three-manifold also induces the marking of an isometry. For the remaining results assume M has no conjugate points. In dimension four, with N nonpositive, marked isometry holds whenever each point of N admits a scale a > 0 satisfying two integral curvature bounds on unit-speed segments of length ≤ 1/a in the closed ball of radius 6/a (including [−11,−1] and examples with open flat balls). In dimensions 5,6,7, marked isometry holds when each point of N admits a scale a > 0 with a² ≤ −sec_N ≤ ba² on the closed ball of radius 6/a, for b = 8,6,5 respectively, covering one-sided global 1/5-pinching (a² ≤ −sec_N ≤ 5a² for one global a > 0) for n = 4,5,6,7. For strictly negative N (n ≥ 3), we also prove uniform small-diameter criteria, construct projection times recovering distances on both covers, and recover normalized slope spectra from long-segment volume ratios at n−1 distinct weights along any dense forward orbit with terminal vectors known. Continuing the geometry of these slope fields, we study the interpolated (n−1)-plane distributions D_s (all vectors (sP_t e, e)), where the planes of all (P_t e, e) are the direction-sphere tangent planes transported to shift t and s ∈ (0,1): two distinct involutive weights at t ≠ 0 characterize constant curvature (giving marked isometry); for divergence-free curvature one weight at arbitrarily large shifts suffices; for ordinary spheres of a real analytic negatively curved metric of nonconstant curvature only finitely many radii in any bounded interval occur; and for a real analytic source only finitely many shifts occur whenever two explicit target ratios disagree. Independently of marked lengths, for an open dense set of smooth metrics on any closed connected n-manifold (n ≥ 3, no curvature assumption), two horizontal frame fields and n(n+1)−2 of their iterated brackets span the tangent space to the orthonormal frame bundle everywhere, so any frame reaches any other in its component by finitely many geodesic moves along ± its first two vectors. On a strictly negatively curved target (n ≥ 4) with this spanning property, an involutive weight s ∈ (0,1) forces rank P_t = 0, 1 or n−1. If M is also strictly negatively curved, the admissible shifts between the extreme focal times form, for any nonisometric marking, a set of Hausdorff dimension at most zero (and finitely many on every bounded interval for any marking if M is real analytic). Simple folds also yield a pointwise curvature-rank obstruction valid for an open dense set of algebraic curvature tensors at one vector when n ≥ 7. The unrestricted Burns–Katok conjecture in dimensions n ≥ 4 remains open.

## Contents

- `paper/marked_lengths_anosov_rigidity_v2.pdf`: the paper (v2, 129 pages).
- `paper/marked_lengths_anosov_rigidity_v2.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization files (see `lean/README.md`).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_marked_lengths_anosov_rigidity/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_marked_lengths_anosov_rigidity/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 04:50:16 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982406** (`2026-12-31 06:22:43 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_marked_lengths_anosov_rigidity/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_marked_lengths_anosov_rigidity/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 02:45:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982563** (`2027-01-01 03:15:16 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
