#include <stdio.h>
#include <stdint.h>
#include "sbp_cnn_rnn.h"

int main(void) {
    int32_t beta = 0;
    uint32_t shape[3] = {2u, 4u, 4u};
    sbp_tensor_desc_t t = sbp_tensor_make_contig(3u, shape, 16u, 0u);
    uint32_t idx[3] = {1u, 2u, 3u};
    if (sbp_tensor_numel(&t) != 32u || sbp_tensor_offset(&t, idx) != 27u) return 1;

    uint16_t img16[16], kern16[9], out16[4], pool16[1];
    uint8_t  img8[16],  kern8[9],  out8[4],  pool8[1];
    for (uint32_t i = 0; i < 16; i++) { img16[i] = (uint16_t)(0x8100u + i * 16u); img8[i] = (uint8_t)(0x84u + i); }
    for (uint32_t i = 0; i < 9; i++)  { kern16[i] = (uint16_t)SBP_ML_SBP16_ONE; kern8[i] = (uint8_t)SBP_ML_SBP8_ONE; }

    sbp_cnn_conv2d_sbp8(img8, 4u, 4u, kern8, 3u, 3u, out8, 1u, &beta);
    sbp_cnn_conv2d_sbp16(img16, 4u, 4u, kern16, 3u, 3u, out16, 1u, &beta);
    sbp_cnn_maxpool2d_sbp8(out8, 2u, 2u, 2u, pool8);
    sbp_cnn_maxpool2d_sbp16(out16, 2u, 2u, 2u, pool16);

    uint8_t img_p8[16], kern_p8[9], out_p8[4];
    uint16_t img_p16[16], kern_p16[9], out_p16[4];
    for (uint32_t i = 0; i < 16; i++) { img_p8[i] = (uint8_t)(0x42u + i); img_p16[i] = (uint16_t)(0x8020u + i); }
    for (uint32_t i = 0; i < 9; i++)  { kern_p8[i] = 0x40u; kern_p16[i] = 0x8000u; }
    sbp_cnn_conv2d_p8_71(img_p8, 4u, 4u, kern_p8, 3u, 3u, out_p8, 1u, &beta);
    sbp_cnn_conv2d_p16_88(img_p16, 4u, 4u, kern_p16, 3u, 3u, out_p16, 1u, &beta);

    uint8_t h8 = sbp_rnn_step_sbp8(0x88u, 0x90u, 0xC0u, 0xC0u, 0x80u, &beta);
    uint16_t h16 = sbp_rnn_step_sbp16(0x8200u, 0x8400u, 0xC000u, 0xC000u, 0x8000u, &beta);
    uint8_t hp8 = sbp_rnn_step_p8_44(0x82u, 0x83u, 0x80u, 0x80u, 0x80u, &beta);
    uint16_t hp16 = sbp_rnn_step_p16_88(0x8020u, 0x8030u, 0x8000u, 0x8000u, 0x8000u, &beta);
    uint16_t g16 = sbp_gru_step_sbp16(0x8200u, 0x8400u, 0xC000u, 0xC000u, 0xC000u, &beta);
    uint16_t c16 = 0x8200u, hl16 = 0x8100u;
    sbp_lstm_step_sbp16(&c16, &hl16, 0x8300u, 0xC000u, 0xC000u, 0xC000u, 0xC000u, &beta);

    printf("test_cnn_rnn PASS: pool8=0x%02X pool16=0x%04X p8=0x%02X p16=0x%04X h8=0x%02X h16=0x%04X hp8=0x%02X hp16=0x%04X gru=0x%04X lstm=(0x%04X,0x%04X) beta=%d\n",
           pool8[0], pool16[0], out_p8[0], out_p16[0], h8, h16, hp8, hp16, g16, c16, hl16, beta);
    return 0;
}
