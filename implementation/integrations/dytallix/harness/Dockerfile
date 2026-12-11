# Plan 2 Task 9 step 4 (P2-R72): the tower end-to-end image (run_tower_e2e.py's
# dyt-tower-e2e-build) plus this repository's committee: MP-SPDZ at the pinned
# commit with the malicious-ATLAS overlay (scripts/desktop/install.sh, which also
# runs the n = 3 FIPS 204 preflight), and latagg-checkpoint. Private: built
# locally from a `git archive` of this repository (build_image.sh), never pushed.
# The committee only (the devnet runs in the e2e image): Debian 13 for OpenSSL 3.5, which the
# post-quantum TLS patch for MP-SPDZ (since e573a79) requires; bookworm's 3.0 cannot.
FROM rust:1-trixie
# the packages scripts/desktop/install.sh requires on apt systems (its pkgs list), plus m4 and yasm
RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
        build-essential clang make cmake automake libtool git python3 curl ca-certificates time \
        openssl libssl-dev libgmp-dev libntl-dev libsodium-dev libboost-dev libboost-filesystem-dev \
        libboost-iostreams-dev libboost-thread-dev iproute2 procps m4 yasm python3-cryptography \
    && rm -rf /var/lib/apt/lists/*
COPY . /opt/latagg-src
RUN git -C /opt/latagg-src init -q && git -C /opt/latagg-src add -A \
    && git -C /opt/latagg-src -c user.email=harness@local -c user.name=harness commit -q -m snapshot
RUN bash /opt/latagg-src/scripts/desktop/install.sh --from-local /opt/latagg-src --workdir /opt/latagg \
        --no-deps --no-sweep --no-churn --no-evidence --yes
RUN cd /opt/latagg/lattice-aggregation && cargo build -q --all-features --bin latagg-checkpoint
