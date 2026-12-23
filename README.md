<div align="center">

# CRIMSON ENGINE

### LET THE WORLD TURN CRIMSON.

![Version](https://img.shields.io/badge/version-1.0-BF002D?style=for-the-badge)
![Language](https://img.shields.io/badge/language-C-BF002D?style=for-the-badge)
![Protocol](https://img.shields.io/badge/protocol-UCI-BF002D?style=for-the-badge)
![SIMD](https://img.shields.io/badge/SIMD-AVX--512-BF002D?style=for-the-badge)

**26.7 ns incremental update + output · 1.718M search NPS**

*Classical search. Neural evaluation. Relentless optimization.*

[Website](https://transfinited.lol) · [Architecture](#architecture) · [Benchmarks](#benchmarks) · [Getting-started](#getting-started)

</div>

---

Crimson Engine is an experimental UCI chess engine written in C, combining classical search with neural position evaluation and a growing family of specialized neural networks.

> Speed is not an afterthought. It is part of the architecture.

The goal is simple: spend fewer cycles evaluating positions and more of them finding the best move.

## Architecture

### The neural arsenal

| Module | Role | Status |
| :--- | :--- | :--- |
| **Solar Flare** | Lightweight incremental NNUE | Core evaluator |
| **Final Destination** | LSTM-based move ordering | Experimental |
| **Eternal Silence** | Transformer-based position evaluation | Research |
| **Forbidden Path** | Tactical volatility prediction | Research |
| **Event Horizon** | Neural search control | Planned |

The core search uses alpha-beta techniques. Experimental neural components are intended to complement classical search rather than replace its tactical verification.

## Benchmarks

| Incremental update + output | Search throughput | Completed depth |
| :---: | :---: | :---: |
| **26.7 ns** | **1.718M NPS** | **21** |

Reported development measurements; see the conditions below.

### Solar Flare — AVX-512

Reported microbenchmark on Intel Core i5-11400F:

| Operation | Latency |
| :--- | ---: |
| Incremental update (both perspectives) | **11.4 ns** |
| Output layer | **15.3 ns** |
| Update + output (sum) | **26.7 ns** |
| Full accumulator refresh | 847.1 ns |

The summed incremental latency corresponds to a theoretical rate of **37.45 million evaluations per second**, excluding search and other overhead. This is not search NPS.

### Search performance

Starting-position UCI search, reported development build:

| Depth | Nodes | Time | NPS |
| ---: | ---: | ---: | ---: |
| 15 | 548,531 | 328 ms | 1,672,350 |
| 16 | 881,732 | 516 ms | 1,708,782 |
| 17 | 1,617,782 | 953 ms | 1,697,567 |
| 18 | 2,743,939 | 1,610 ms | 1,704,309 |
| 19 | 4,498,438 | 2,625 ms | 1,713,690 |
| 20 | 7,099,394 | 4,141 ms | 1,714,415 |
| 21 | 13,343,441 | 7,766 ms | **1,718,187** |

```text
info depth 21 seldepth 34 score cp 15 nodes 13343441 time 7766 nps 1718187
bestmove e2e4
```

*13 million nodes later, still e4. Good.*

These are developer-reported measurements, not independently verified results or an Elo estimate. Performance varies with hardware, compiler, weights and search settings.

## Getting started

Use a compatible release binary and its matching network weights. Add the executable to a UCI-compatible chess GUI, or run it directly in a terminal:

```text
uci
isready
position startpos
go movetime 10000
```

Development benchmark commands:

```text
nnubench
bench
```

### Building from source

Example GCC build from the directory containing `main.c`:

```bash
gcc -O3 -march=native -o CrimsonEngine main.c -lm
```

On Windows, use `CrimsonEngine.exe` as the output name. Native builds are intended for the CPU on which they are compiled; distribute portable builds separately. Keep matching network files available to the executable.

## Roadmap

**There is always room for a stronger engine.**

- Improve evaluation accuracy without sacrificing incremental speed.
- Refine neural move ordering and measure its contribution through controlled matches.
- Investigate transformer evaluation and adaptive search control.
- Expand reproducible benchmarks and independent strength testing.

## License

See the repository's `LICENSE` file for the applicable terms. Network weights and training datasets may have separate terms.

---

<div align="center">

**CRIMSON ENGINE**

*Let the world turn crimson.*

</div>
