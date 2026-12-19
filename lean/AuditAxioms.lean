import MockLiePBW

-- Section 1: KField / KVec / MockLieAlg core
#print axioms MockLiePBW.KField.add_zero
#print axioms MockLiePBW.KField.add_neg_cancel
#print axioms MockLiePBW.KField.mul_one
#print axioms MockLiePBW.KField.right_distrib
#print axioms MockLiePBW.KField.mul_zero
#print axioms MockLiePBW.KField.zero_mul
#print axioms MockLiePBW.KField.neg_mul
#print axioms MockLiePBW.KField.mul_neg
#print axioms MockLiePBW.KField.neg_zero
#print axioms MockLiePBW.KField.inv_mul_cancel
#print axioms MockLiePBW.KField.eq_zero_of_mul_eq_zero
#print axioms MockLiePBW.KField.mul_ne_zero
#print axioms MockLiePBW.KField.sub_self
#print axioms MockLiePBW.KField.sub_eq_zero_iff
#print axioms MockLiePBW.KField.add_left_cancel
#print axioms MockLiePBW.KField.neg_neg
#print axioms MockLiePBW.KField.neg_add
#print axioms MockLiePBW.KField.mul_two
#print axioms MockLiePBW.KField.mul_three
#print axioms MockLiePBW.KField.mul_four
#print axioms MockLiePBW.KField.char3_four_eq_one
#print axioms MockLiePBW.KField.char3_two_eq_neg_one
#print axioms MockLiePBW.KField.char3_two_ne_zero
#print axioms MockLiePBW.KField.ninety_six_ne_zero
#print axioms MockLiePBW.KVec.eq_zero_of_smul_eq_zero
#print axioms MockLiePBW.MockLieAlg.bmul_add_right
#print axioms MockLiePBW.MockLieAlg.bmul_smul_right
#print axioms MockLiePBW.MockLieAlg.bmul_zero_left
#print axioms MockLiePBW.MockLieAlg.bmul_zero_right

-- Section 2: Complete Resolution of Zusmanovich conj-pbw
#print axioms MockLiePBW.exists_sq_ne_zero
#print axioms MockLiePBW.self_mul_sq_eq_zero
#print axioms MockLiePBW.lin_indep_self_sq
#print axioms MockLiePBW.env_mul_comm_sq
#print axioms MockLiePBW.env_mul_sq_eq_triple
#print axioms MockLiePBW.env_mul_sq_eq_zero
#print axioms MockLiePBW.env_straighten_swap
#print axioms MockLiePBW.env_expand_pair_straightened
#print axioms MockLiePBW.exists_nonzero_minor_fin
#print axioms MockLiePBW.pbw_conjecture_resolution

-- Section 3: Complete Characteristic-3 Classification
#print axioms MockLiePBW.char3_idempotent_jacobi
#print axioms MockLiePBW.idempMul_one_left
#print axioms MockLiePBW.idempMul_one_right
#print axioms MockLiePBW.idempMul_e_sq
#print axioms MockLiePBW.idempMul_anticomm
#print axioms MockLiePBW.char3_idemp_pbw_indep
#print axioms MockLiePBW.unhalvedMul_anticomm_char3
#print axioms MockLiePBW.char3_quad_jacobi_forces_zero
#print axioms MockLiePBW.char3_nonquad_pbw_obstruction

-- Section 4: Structural Bridges for Theorems 2 and 3
#print axioms MockLiePBW.sl3_transitive_nonzero
#print axioms MockLiePBW.hilbert_dim_52
#print axioms MockLiePBW.hilbert_dim_44
#print axioms MockLiePBW.hilbert_kernel_8
#print axioms MockLiePBW.glennie_factorization_96
#print axioms MockLiePBW.dim_ge_44_bridge
#print axioms MockLiePBW.imax_mul_closed
#print axioms MockLiePBW.imax_top_in_ker
#print axioms MockLiePBW.ideal_subset_imax
#print axioms MockLiePBW.dual_certificate_injective
