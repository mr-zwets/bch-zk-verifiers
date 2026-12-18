OUTPUT_ARCH(riscv)
ENTRY(_start)

SECTIONS
{
    . = 0x00010000;

    .text : {
        *(.text.start)
        *(.text .text.*)
    }

    .rodata : ALIGN(4) {
        *(.rodata .rodata.*)
        *(.srodata .srodata.*)
    }

    .data : ALIGN(4) {
        *(.data .data.*)
        *(.sdata .sdata.*)
    }

    .bss : ALIGN(4) {
        __bss_start = .;
        *(.bss .bss.*)
        *(.sbss .sbss.*)
        *(COMMON)
        __bss_end = .;
    }

    _stack_top = 0x00040000;
}
