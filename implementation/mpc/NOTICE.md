# Third-party notice: MP-SPDZ

`mp-spdz-malicious-atlas/` is written against MP-SPDZ internals (protocol, share and machine templates) and is meant to be compiled inside an MP-SPDZ checkout. `mp-spdz-patches/` are patches to MP-SPDZ itself. Both are derived works of MP-SPDZ:

- Upstream: https://github.com/data61/MP-SPDZ
- Pinned commit: `6a2256e327b507918859f605735543bb32a39d9d` (see `scripts/desktop/install.sh`, `MPSPDZ_COMMIT`)
- License: BSD 3-Clause, copyright CSIRO. Full text in [`LICENSE-MP-SPDZ.txt`](LICENSE-MP-SPDZ.txt), copied from that commit.

MP-SPDZ itself is not vendored. It is fetched at the pinned commit at build time. Our own changes in these two directories are also offered under the MIT license of this repository, without affecting the BSD terms of the MP-SPDZ code they modify.

The `.mpc` programs in `Programs/Source/` are our own and MIT licensed. They are compiled by MP-SPDZ's compiler.
