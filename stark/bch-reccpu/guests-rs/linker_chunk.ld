OUTPUT_ARCH(riscv)
ENTRY(_start)

PHDRS
{
    text   PT_LOAD FLAGS(5); /* PF_R | PF_X */
    rodata PT_LOAD FLAGS(4); /* PF_R */
    bss    PT_LOAD FLAGS(6); /* PF_R | PF_W */
}

SECTIONS
{
    /* RO code + .rodata strictly < 0x0002_0000 (L0B_CHUNK_P2 hardware RO-protection window) */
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

    ASSERT(. <= 0x00018000, "RO .text+.rodata exceeded L0B_CHUNK_P2 boot ROM budget (< 0x00020000)")

    .data : ALIGN(4) {
        *(.data .data.*)
        *(.sdata .sdata.*)
    } :rodata
    ASSERT(SIZEOF(.data) == 0, "Multi-chunk IVC guests must not have initialized .data (use .rodata or stack)")

    /* Zero-initialized RW RAM: 992 words = 3,968 B at 0x0002_0000 .. 0x0002_0F80 */
    . = 0x00020000;
    .bss : ALIGN(4) {
        __bss_start = .;
        *(.bss .bss.*)
        *(.sbss .sbss.*)
        *(COMMON)
        . = ALIGN(4);
        __bss_end = .;
    } :bss

    ASSERT(. <= 0x00020400, ".bss too large for 3,968 B chunk RW window")

    _stack_top = 0x00020F80;

    /DISCARD/ : {
        *(.eh_frame*)
        *(.debug*)
        *(.comment)
        *(.note*)
    }
}
