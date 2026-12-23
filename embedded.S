#if defined(_WIN32) && defined(__i386__)
#define ce_sf_start _ce_sf_start
#define ce_sf_end _ce_sf_end
#define ce_fd_start _ce_fd_start
#define ce_fd_end _ce_fd_end
#define ce_book_start _ce_book_start
#define ce_book_end _ce_book_end
#endif

#ifdef _WIN32
.section .rdata,"dr"
#else
.section .rodata,"a",@progbits
#endif

.balign 64
.globl ce_sf_start, ce_sf_end
ce_sf_start:
.incbin "weights/solar_flare.bin"
ce_sf_end:

.balign 64
.globl ce_fd_start, ce_fd_end
ce_fd_start:
.incbin "weights/final_destination.bin"
ce_fd_end:

.balign 16
.globl ce_book_start, ce_book_end
ce_book_start:
.incbin "Perfect2023.bin"
ce_book_end:

#ifndef _WIN32
.section .note.GNU-stack,"",@progbits
#endif
