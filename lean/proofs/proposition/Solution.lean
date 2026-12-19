import Target

universe u v

private abbrev LiftC6162 := ULift.{u} ℂ

private def liftC6162RingEquiv : LiftC6162.{u} ≃+* ℂ := ULift.ringEquiv

private instance : IsAlgClosed LiftC6162.{u} :=
  IsAlgClosed.of_exists_root _ fun p _ hp => by
    have hdeg : (p.map liftC6162RingEquiv.toRingHom).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective liftC6162RingEquiv.injective]
      exact hp.degree_pos.ne'
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p.map liftC6162RingEquiv.toRingHom) hdeg
    refine ⟨liftC6162RingEquiv.symm z, ?_⟩
    apply liftC6162RingEquiv.injective
    rw [map_zero]
    have hmap : liftC6162RingEquiv.toRingHom (p.eval (liftC6162RingEquiv.symm z)) =
        (p.map liftC6162RingEquiv.toRingHom).eval z := by
      rw [Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂,
        RingHom.comp_id, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.apply_symm_apply]
    exact hmap.trans hz

private structure CounterR6162 : Type v where
  val : ULift.{v} (Fin 5 → ℂ)

private def coord6162 (a : CounterR6162.{v}) (i : Fin 5) : ℂ := a.val.down i

private lemma counterR6162_ext {a b : CounterR6162.{v}} (h : ∀ i, coord6162 a i = coord6162 b i) :
    a = b := by
  cases a with | mk va =>
  cases b with | mk vb =>
  cases va with | up fa =>
  cases vb with | up fb =>
  congr 1; congr 1; funext i; exact h i

private def mkR6162 (f : Fin 5 → ℂ) : CounterR6162.{v} := ⟨ULift.up f⟩

private def counterMul6162 (a b : CounterR6162.{v}) : CounterR6162.{v} :=
  mkR6162 fun i =>
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => coord6162 a 0 * coord6162 b 0
    | ⟨3, _⟩ => coord6162 a 1 * coord6162 b 1
    | ⟨4, _⟩ =>
      coord6162 a 0 * coord6162 b 2 + coord6162 a 2 * coord6162 b 0 +
      coord6162 a 1 * coord6162 b 3 + coord6162 a 3 * coord6162 b 1

private instance : Add CounterR6162.{v} where
  add a b := mkR6162 fun i => coord6162 a i + coord6162 b i

private instance : Zero CounterR6162.{v} where
  zero := mkR6162 fun _ => 0

private instance : Neg CounterR6162.{v} where
  neg a := mkR6162 fun i => -coord6162 a i

private instance : Sub CounterR6162.{v} where
  sub a b := mkR6162 fun i => coord6162 a i - coord6162 b i

private instance : SMul LiftC6162.{u} CounterR6162.{v} where
  smul c a := mkR6162 fun i => c.down * coord6162 a i

private instance : Mul CounterR6162.{v} where
  mul := counterMul6162

private lemma coord6162_add (a b : CounterR6162.{v}) (i : Fin 5) :
    coord6162 (a + b) i = coord6162 a i + coord6162 b i := rfl
private lemma coord6162_zero (i : Fin 5) : coord6162 (0 : CounterR6162.{v}) i = 0 := rfl
private lemma coord6162_smul (c : LiftC6162.{u}) (a : CounterR6162.{v}) (i : Fin 5) :
    coord6162 (c • a) i = c.down * coord6162 a i := rfl
private lemma coord6162_mul_0 (a b : CounterR6162.{v}) : coord6162 (a * b) 0 = 0 := rfl
private lemma coord6162_mul_1 (a b : CounterR6162.{v}) : coord6162 (a * b) 1 = 0 := rfl
private lemma coord6162_mul_2 (a b : CounterR6162.{v}) :
    coord6162 (a * b) 2 = coord6162 a 0 * coord6162 b 0 := rfl
private lemma coord6162_mul_3 (a b : CounterR6162.{v}) :
    coord6162 (a * b) 3 = coord6162 a 1 * coord6162 b 1 := rfl
private lemma coord6162_mul_4 (a b : CounterR6162.{v}) :
    coord6162 (a * b) 4 =
      coord6162 a 0 * coord6162 b 2 + coord6162 a 2 * coord6162 b 0 +
      coord6162 a 1 * coord6162 b 3 + coord6162 a 3 * coord6162 b 1 := rfl

private instance : AddCommGroup CounterR6162.{v} where
  add_assoc _ _ _ := counterR6162_ext fun _ => add_assoc _ _ _
  zero_add _ := counterR6162_ext fun _ => zero_add _
  add_zero _ := counterR6162_ext fun _ => add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := counterR6162_ext fun _ => neg_add_cancel _
  add_comm _ _ := counterR6162_ext fun _ => add_comm _ _
  sub_eq_add_neg _ _ := counterR6162_ext fun _ => sub_eq_add_neg _ _

private instance : NonUnitalCommRing CounterR6162.{v} where
  mul_assoc a b c := by
    apply counterR6162_ext; intro i; fin_cases i
    · rfl
    · rfl
    · change coord6162 (a * b) 0 * coord6162 c 0 = coord6162 a 0 * coord6162 (b * c) 0
      simp [coord6162_mul_0]
    · change coord6162 (a * b) 1 * coord6162 c 1 = coord6162 a 1 * coord6162 (b * c) 1
      simp [coord6162_mul_1]
    · change coord6162 (a * b) 0 * coord6162 c 2 + coord6162 (a * b) 2 * coord6162 c 0 +
             coord6162 (a * b) 1 * coord6162 c 3 + coord6162 (a * b) 3 * coord6162 c 1 =
             coord6162 a 0 * coord6162 (b * c) 2 + coord6162 a 2 * coord6162 (b * c) 0 +
             coord6162 a 1 * coord6162 (b * c) 3 + coord6162 a 3 * coord6162 (b * c) 1
      simp [coord6162_mul_0, coord6162_mul_1, coord6162_mul_2, coord6162_mul_3]
      ring
  zero_mul a := by
    apply counterR6162_ext; intro i; fin_cases i <;>
      simp [coord6162_mul_0, coord6162_mul_1, coord6162_mul_2, coord6162_mul_3,
        coord6162_mul_4, coord6162_zero]
  mul_zero a := by
    apply counterR6162_ext; intro i; fin_cases i <;>
      simp [coord6162_mul_0, coord6162_mul_1, coord6162_mul_2, coord6162_mul_3,
        coord6162_mul_4, coord6162_zero]
  left_distrib a b c := by
    apply counterR6162_ext; intro i; fin_cases i
    · simp [coord6162_add, coord6162_mul_0]
    · simp [coord6162_add, coord6162_mul_1]
    · simp [coord6162_add, coord6162_mul_2]; ring
    · simp [coord6162_add, coord6162_mul_3]; ring
    · simp [coord6162_add, coord6162_mul_4]; ring
  right_distrib a b c := by
    apply counterR6162_ext; intro i; fin_cases i
    · simp [coord6162_add, coord6162_mul_0]
    · simp [coord6162_add, coord6162_mul_1]
    · simp [coord6162_add, coord6162_mul_2]; ring
    · simp [coord6162_add, coord6162_mul_3]; ring
    · simp [coord6162_add, coord6162_mul_4]; ring
  mul_comm a b := by
    apply counterR6162_ext; intro i; fin_cases i
    · rfl
    · rfl
    · simp [coord6162_mul_2]; ring
    · simp [coord6162_mul_3]; ring
    · simp [coord6162_mul_4]; ring

private instance : Module LiftC6162.{u} CounterR6162.{v} where
  one_smul _ := counterR6162_ext fun _ => one_mul _
  mul_smul _ _ _ := counterR6162_ext fun _ => mul_assoc _ _ _
  smul_zero _ := counterR6162_ext fun _ => mul_zero _
  smul_add _ _ _ := counterR6162_ext fun _ => mul_add _ _ _
  add_smul _ _ _ := counterR6162_ext fun _ => add_mul _ _ _
  zero_smul _ := counterR6162_ext fun _ => zero_mul _

private instance : SMulCommClass LiftC6162.{u} CounterR6162.{v} CounterR6162.{v} where
  smul_comm c a b := by
    apply counterR6162_ext; intro i; fin_cases i
    · simp [coord6162_smul, coord6162_mul_0]
    · simp [coord6162_smul, coord6162_mul_1]
    · simp [coord6162_smul, coord6162_mul_2]; ring
    · simp [coord6162_smul, coord6162_mul_3]; ring
    · simp [coord6162_smul, coord6162_mul_4]; ring

private instance : IsScalarTower LiftC6162.{u} CounterR6162.{v} CounterR6162.{v} where
  smul_assoc c a b := by
    apply counterR6162_ext; intro i; fin_cases i
    · simp [coord6162_smul, coord6162_mul_0]
    · simp [coord6162_smul, coord6162_mul_1]
    · simp [coord6162_smul, coord6162_mul_2]; ring
    · simp [coord6162_smul, coord6162_mul_3]; ring
    · simp [coord6162_smul, coord6162_mul_4]; ring

private def counterEquiv6162 : CounterR6162.{v} ≃ₗ[LiftC6162.{u}] (Fin 5 → LiftC6162.{u}) where
  toFun a i := ULift.up (coord6162 a i)
  invFun f := mkR6162 fun i => (f i).down
  left_inv _ := counterR6162_ext fun _ => rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private instance : FiniteDimensional LiftC6162.{u} CounterR6162.{v} :=
  (counterEquiv6162.{u, v}).symm.finiteDimensional

private lemma finrank_counterR6162 : Module.finrank LiftC6162.{u} CounterR6162.{v} = 5 := by
  rw [(counterEquiv6162.{u, v}).finrank_eq, Module.finrank_fin_fun]

private def filt1_6162 : Submodule LiftC6162.{u} CounterR6162.{v} where
  carrier := { a | coord6162 a 0 = 0 ∧ coord6162 a 1 = 0 }
  add_mem' := by
    rintro a b ⟨h0, h1⟩ ⟨g0, g1⟩
    exact ⟨by simp [coord6162_add, h0, g0], by simp [coord6162_add, h1, g1]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := by
    rintro c a ⟨h0, h1⟩
    exact ⟨by simp [coord6162_smul, h0], by simp [coord6162_smul, h1]⟩

private def filt2_6162 : Submodule LiftC6162.{u} CounterR6162.{v} where
  carrier := { a | coord6162 a 0 = 0 ∧ coord6162 a 1 = 0 ∧ coord6162 a 2 = 0 ∧ coord6162 a 3 = 0 }
  add_mem' := by
    rintro a b ⟨h0, h1, h2, h3⟩ ⟨g0, g1, g2, g3⟩
    exact ⟨by simp [coord6162_add, h0, g0], by simp [coord6162_add, h1, g1],
           by simp [coord6162_add, h2, g2], by simp [coord6162_add, h3, g3]⟩
  zero_mem' := ⟨rfl, rfl, rfl, rfl⟩
  smul_mem' := by
    rintro c a ⟨h0, h1, h2, h3⟩
    exact ⟨by simp [coord6162_smul, h0], by simp [coord6162_smul, h1],
           by simp [coord6162_smul, h2], by simp [coord6162_smul, h3]⟩

private lemma algPow_1_le_6162 :
    BergmanQuestion18.algebraPower (F := LiftC6162.{u}) (R := CounterR6162.{v}) 1 ≤ filt1_6162 := by
  rw [BergmanQuestion18.algebraPower, Submodule.map₂_le]
  intro a _ b _
  exact ⟨coord6162_mul_0 a b, coord6162_mul_1 a b⟩

private lemma algPow_2_le_6162 :
    BergmanQuestion18.algebraPower (F := LiftC6162.{u}) (R := CounterR6162.{v}) 2 ≤ filt2_6162 := by
  rw [BergmanQuestion18.algebraPower, Submodule.map₂_le]
  intro a ha b _
  have h := algPow_1_le_6162 ha
  refine ⟨coord6162_mul_0 a b, coord6162_mul_1 a b, ?_, ?_⟩
  · change coord6162 a 0 * coord6162 b 0 = 0; rw [h.1, zero_mul]
  · change coord6162 a 1 * coord6162 b 1 = 0; rw [h.2, zero_mul]

private lemma algPow_3_eq_bot_6162 :
    BergmanQuestion18.algebraPower (F := LiftC6162.{u}) (R := CounterR6162.{v}) 3 = ⊥ := by
  rw [eq_bot_iff, BergmanQuestion18.algebraPower, Submodule.map₂_le]
  intro a ha b _
  have h := algPow_2_le_6162 ha
  rw [Submodule.mem_bot]
  apply counterR6162_ext; intro i; fin_cases i
  · exact coord6162_mul_0 a b
  · exact coord6162_mul_1 a b
  · change coord6162 a 0 * coord6162 b 0 = 0; rw [h.1, zero_mul]
  · change coord6162 a 1 * coord6162 b 1 = 0; rw [h.2.1, zero_mul]
  · change coord6162 a 0 * coord6162 b 2 + coord6162 a 2 * coord6162 b 0 +
           coord6162 a 1 * coord6162 b 3 + coord6162 a 3 * coord6162 b 1 = 0
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; ring

private def counterU6162 : Submodule LiftC6162.{u} CounterR6162.{v} where
  carrier := { a | coord6162 a 0 = 0 ∧ coord6162 a 1 = 0 ∧ coord6162 a 4 = 0 }
  add_mem' := by
    rintro a b ⟨h0, h1, h4⟩ ⟨g0, g1, g4⟩
    exact ⟨by simp [coord6162_add, h0, g0], by simp [coord6162_add, h1, g1],
           by simp [coord6162_add, h4, g4]⟩
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' := by
    rintro c a ⟨h0, h1, h4⟩
    exact ⟨by simp [coord6162_smul, h0], by simp [coord6162_smul, h1],
           by simp [coord6162_smul, h4]⟩

private def mkU6162 (f : Fin 2 → LiftC6162.{u}) : counterU6162.{u, v} :=
  ⟨mkR6162 fun i =>
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => (f 0).down
    | ⟨3, _⟩ => (f 1).down
    | ⟨4, _⟩ => 0, ⟨rfl, rfl, rfl⟩⟩

private def counterUEquiv6162 : counterU6162.{u, v} ≃ₗ[LiftC6162.{u}] (Fin 2 → LiftC6162.{u}) where
  toFun a := ![ULift.up (coord6162 a.1 2), ULift.up (coord6162 a.1 3)]
  invFun := mkU6162
  left_inv a := by
    apply Subtype.ext
    apply counterR6162_ext; intro i; fin_cases i
    · exact a.2.1.symm
    · exact a.2.2.1.symm
    · rfl
    · rfl
    · exact a.2.2.2.symm
  right_inv _ := by
    funext i; fin_cases i <;> rfl
  map_add' _ _ := by
    funext i; fin_cases i <;> rfl
  map_smul' _ _ := by
    funext i; fin_cases i <;> rfl

private lemma finrank_counterU6162 : Module.finrank LiftC6162.{u} counterU6162.{u, v} = 2 := by
  rw [(counterUEquiv6162.{u, v}).finrank_eq, Module.finrank_fin_fun]

private def mkRoot6162 (α β : ℂ) : CounterR6162.{v} :=
  mkR6162 fun i =>
    match i with
    | ⟨0, _⟩ => α
    | ⟨1, _⟩ => β
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => 0

private lemma powSucc_1_mkRoot6162 (α β : ℂ) (a : CounterR6162.{v})
    (hu0 : coord6162 a 0 = 0) (hu1 : coord6162 a 1 = 0) (hu4 : coord6162 a 4 = 0)
    (hα : α ^ 2 = coord6162 a 2) (hβ : β ^ 2 = coord6162 a 3) :
    BergmanQuestion18.powSucc (mkRoot6162.{v} α β) 1 = a := by
  change mkRoot6162 α β * mkRoot6162 α β = a
  apply counterR6162_ext; intro i; fin_cases i
  · exact hu0.symm
  · exact hu1.symm
  · change α * α = coord6162 a 2; rw [← sq, hα]
  · change β * β = coord6162 a 3; rw [← sq, hβ]
  · change α * 0 + 0 * α + β * 0 + 0 * β = coord6162 a 4; rw [hu4]; ring

private lemma powSucc_2_mkRoot6162_val4 (α β : ℂ) :
    coord6162 (BergmanQuestion18.powSucc (mkRoot6162.{v} α β) 2) 4 = α ^ 3 + β ^ 3 := by
  change coord6162 ((mkRoot6162.{v} α β * mkRoot6162.{v} α β) * mkRoot6162.{v} α β) 4 = α ^ 3 + β ^ 3
  rw [coord6162_mul_4, coord6162_mul_0, coord6162_mul_1, coord6162_mul_2, coord6162_mul_3]
  change 0 * 0 + α * α * α + 0 * 0 + β * β * β = α ^ 3 + β ^ 3
  ring

private lemma exists_witness_6162 (a : CounterR6162.{v})
    (hu0 : coord6162 a 0 = 0) (hu1 : coord6162 a 1 = 0) (hu4 : coord6162 a 4 = 0) (hne : a ≠ 0) :
    ∃ r : CounterR6162.{v},
      BergmanQuestion18.powSucc r (2 - 1) = a ∧
      BergmanQuestion18.powSucc r (3 - 1) ≠ 0 := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (coord6162 a 2) (by norm_num : 0 < 2)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (coord6162 a 3) (by norm_num : 0 < 2)
  by_cases hsum : α ^ 3 + β ^ 3 = 0
  · refine ⟨mkRoot6162 α (-β), ?_, ?_⟩
    · exact powSucc_1_mkRoot6162 α (-β) a hu0 hu1 hu4 hα (by rw [neg_sq, hβ])
    · intro hzero
      have h4 : α ^ 3 + (-β) ^ 3 = 0 := by
        rw [← powSucc_2_mkRoot6162_val4 α (-β), hzero]; rfl
      have hα3 : α ^ 3 = 0 := by
        have : (2 : ℂ) * α ^ 3 = 0 := by linear_combination hsum + h4
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have hβ3 : β ^ 3 = 0 := by
        have : (2 : ℂ) * β ^ 3 = 0 := by linear_combination hsum - h4
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have hα0 : α = 0 := eq_zero_of_pow_eq_zero hα3
      have hβ0 : β = 0 := eq_zero_of_pow_eq_zero hβ3
      apply hne
      apply counterR6162_ext; intro i; fin_cases i
      · exact hu0
      · exact hu1
      · change coord6162 a 2 = 0; rw [← hα, hα0]; norm_num
      · change coord6162 a 3 = 0; rw [← hβ, hβ0]; norm_num
      · exact hu4
  · refine ⟨mkRoot6162 α β, ?_, ?_⟩
    · exact powSucc_1_mkRoot6162 α β a hu0 hu1 hu4 hα hβ
    · intro hzero
      apply hsum
      rw [← powSucc_2_mkRoot6162_val4 α β, hzero]; rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hbound := h LiftC6162 CounterR6162
    ⟨3, algPow_3_eq_bot_6162⟩
    counterU6162 2 3 (by norm_num) (by norm_num)
    (fun a ha hne => exists_witness_6162 a ha.1 ha.2.1 ha.2.2 hne)
  rw [finrank_counterU6162, finrank_counterR6162] at hbound
  omega
