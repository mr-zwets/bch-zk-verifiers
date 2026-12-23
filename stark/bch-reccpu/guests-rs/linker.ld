OUTPUT_ARCH(riscv)
ENTRY(_start)

PHDRS
{
    text   PT_LOAD FLAGS(5); /* PF_R | PF_X */
    rodata PT_LOAD FLAGS(4); /* PF_R */
    data   PT_LOAD FLAGS(6); /* PF_R | PF_W */
}

SECTIONS
{
    . = 0x00010000;

    .text : ALIGN(4) {
        KEEP(*(.text.start))
        *(.text .text.*)
        . = ALIGN(4);
    } :text

    .rodata : ALIGN(4) {
        *(.rodata .rodata.*)
        *(.srodata .srodata.*)
        . = ALIGN(4);
    } :rodata

    .data : ALIGN(4) {
        *(.data .data.*)
        *(.sdata .sdata.*)
        . = ALIGN(4);
    } :data

    .bss : ALIGN(4) {
        __bss_start = .;
        *(.bss .bss.*)
        *(.sbss .sbss.*)
        *(COMMON)
        . = ALIGN(4);
        __bss_end = .;
    } :data

    /* Strictly < 0x0005_0000 to stay within the RV32IM AIR RAM window */
    _stack_top = 0x00040000;

    /DISCARD/ : {
        *(.eh_frame*)
        *(.debug*)
        *(.comment)
        *(.note*)
    }
}
