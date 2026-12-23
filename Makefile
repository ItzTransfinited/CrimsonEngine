CC = gcc
CFLAGS ?= -O3
LDFLAGS ?= -static -s
LDLIBS ?= -lm

ifeq ($(OS),Windows_NT)
TARGET ?= CrimsonEngine.exe
else
TARGET ?= CrimsonEngine
endif

ASSETS = weights/solar_flare.bin weights/final_destination.bin Perfect2023.bin

.PHONY: all clean

all: $(TARGET)

$(TARGET): main.c embedded.S $(ASSETS)
	$(CC) $(CPPFLAGS) -DCE_EMBEDDED $(CFLAGS) main.c embedded.S $(LDFLAGS) -o "$@" $(LDLIBS)

clean:
ifeq ($(OS),Windows_NT)
	cmd /C "if exist $(TARGET) del /Q $(TARGET)"
else
	rm -f "$(TARGET)"
endif
