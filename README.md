# Crimson Engine 1.0

## Build

Place the files in the following layout:

```
main.c
embedded.S
Makefile
build.bat
Perfect2023.bin
weights/
    solar_flare.bin
    final_destination.bin
```

With 64-bit MinGW-w64 GCC installed and on PATH, run `build.bat` or `mingw32-make` (GNU Make). On Linux, run `make` for a native Linux executable.

For a Windows executable cross-compiled from Linux:

```sh
make CC=x86_64-w64-mingw32-gcc TARGET=CrimsonEngine.exe
```

Only the resulting executable is needed at runtime. The three original binary files are needed when building.

## UCI options

- `SolarFlare`: enabled by default.
- `FinalDestination`: enable to use the embedded root move-ordering network.
- `OwnBook`: enable to use the embedded Polyglot book.
- `BookFile`: defaults to `embedded`. A path to an external Polyglot book also works.

Valid external network files in the original locations take priority over the built-in ones. With no external files, the engine uses the embedded weights automatically.

The source can also be compiled without embedded data using `gcc -O3 main.c -o CrimsonEngine.exe -lm`. In that case the binary files must be available separately.
