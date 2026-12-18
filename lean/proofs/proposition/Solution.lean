import Mathlib
import Target

private def q95Fiber {q b : ℕ} (f : Fin q → Fin b) (i : Fin b) : Finset (Fin q) :=
  Finset.univ.filter (fun x => f x = i)

private lemma q95Fiber_disjoint {q b : ℕ} (f : Fin q → Fin b) {i j : Fin b} (hij : i ≠ j) :
    Disjoint (q95Fiber f i) (q95Fiber f j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  simp only [q95Fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
  exact hij (hxi.symm.trans hxj)

private lemma q95Fiber_injective {q b : ℕ} (f : Fin q → Fin b)
    (hne : ∀ i, (q95Fiber f i).Nonempty) : Function.Injective (q95Fiber f) := by
  intro i j hij
  obtain ⟨x, hx⟩ := hne i
  have hxj : x ∈ q95Fiber f j := hij ▸ hx
  simp only [q95Fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx hxj
  exact hx.symm.trans hxj

private def q95FinpartitionOfFun {q b : ℕ} (f : Fin q → Fin b)
    (hne : ∀ i, (q95Fiber f i).Nonempty) :
    Finpartition (Finset.univ : Finset (Fin q)) where
  parts := Finset.univ.image (q95Fiber f)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨j, -, rfl⟩
    exact q95Fiber_disjoint f (fun h => hAB (congrArg (q95Fiber f) h))
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    exact ⟨q95Fiber f (f x), ⟨f x, rfl⟩, by simp [q95Fiber]⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    exact (hne i).ne_empty hi

private lemma q95FinpartitionOfFun_card {q b : ℕ} (f : Fin q → Fin b)
    (hne : ∀ i, (q95Fiber f i).Nonempty) :
    (q95FinpartitionOfFun f hne).parts.card = b := by
  change (Finset.univ.image (q95Fiber f)).card = b
  rw [Finset.card_image_of_injective _ (q95Fiber_injective f hne), Finset.card_univ, Fintype.card_fin]

private lemma q95_equiv_heq {α : Type*} {s t : Finset α} (h : s = t)
    {b : ℕ} (e1 : Fin b ≃ s) (e2 : Fin b ≃ t) (he : ∀ i, (e1 i).val = (e2 i).val) :
    HEq e1 e2 := by
  subst h
  exact heq_of_eq (Equiv.ext fun i => Subtype.ext (he i))

private noncomputable def q95FunEquivPartition {q b : ℕ} (P : Finset (Fin q) → Prop)
    (hP : ∀ B, P B → B.Nonempty) :
    {f : Fin q → Fin b // ∀ i, P (q95Fiber f i)} ≃
      Σ p : {p : q95Partitions q b // ∀ block ∈ p.val.parts, P block},
        (Fin b ≃ p.1.1.parts) where
  toFun := fun ⟨f, hf⟩ =>
    let hne : ∀ i, (q95Fiber f i).Nonempty := fun i => hP _ (hf i)
    let fp := q95FinpartitionOfFun f hne
    let p : q95Partitions q b := ⟨fp, q95FinpartitionOfFun_card f hne⟩
    have hpP : ∀ block ∈ p.val.parts, P block := by
      intro block hblock
      rcases Finset.mem_image.mp hblock with ⟨i, -, rfl⟩
      exact hf i
    let e : Fin b ≃ p.val.parts :=
      Equiv.ofBijective
        (fun i => ⟨q95Fiber f i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
        ⟨fun i j h => q95Fiber_injective f hne (congrArg Subtype.val h),
         fun ⟨B, hB⟩ => by
           rcases Finset.mem_image.mp hB with ⟨i, -, rfl⟩
           exact ⟨i, rfl⟩⟩
    ⟨⟨p, hpP⟩, e⟩
  invFun := fun ⟨⟨⟨fp, _⟩, hpP⟩, e⟩ =>
    let f : Fin q → Fin b := fun x =>
      e.symm ⟨fp.part x, fp.part_mem.mpr (Finset.mem_univ x)⟩
    have hfib : ∀ i, q95Fiber f i = (e i).val := by
      intro i
      ext x
      simp only [q95Fiber, Finset.mem_filter, Finset.mem_univ, true_and, f]
      constructor
      · intro hx
        have hEq : (⟨fp.part x, fp.part_mem.mpr (Finset.mem_univ x)⟩ : fp.parts) = e i := by
          simpa using congrArg e hx
        have hval : fp.part x = (e i).val := congrArg Subtype.val hEq
        rw [← hval]
        exact fp.mem_part (Finset.mem_univ x)
      · intro hx
        have hpart : fp.part x = (e i).val :=
          fp.eq_of_mem_parts (fp.part_mem.mpr (Finset.mem_univ x)) (e i).prop
            (fp.mem_part (Finset.mem_univ x)) hx
        have hsub : (⟨fp.part x, fp.part_mem.mpr (Finset.mem_univ x)⟩ : fp.parts) = e i :=
          Subtype.ext hpart
        rw [hsub, Equiv.symm_apply_apply]
    ⟨f, fun i => by rw [hfib i]; exact hpP (e i).val (e i).prop⟩
  left_inv := fun ⟨f, hf⟩ => by
    apply Subtype.ext
    funext x
    simp only []
    set hne : ∀ i, (q95Fiber f i).Nonempty := fun i => hP _ (hf i)
    set fp := q95FinpartitionOfFun f hne
    have hpart : fp.part x = q95Fiber f (f x) :=
      fp.eq_of_mem_parts (fp.part_mem.mpr (Finset.mem_univ x))
        (Finset.mem_image_of_mem _ (Finset.mem_univ (f x)))
        (fp.mem_part (Finset.mem_univ x))
        (by simp [q95Fiber])
    have hsub : (⟨fp.part x, fp.part_mem.mpr (Finset.mem_univ x)⟩ : fp.parts) =
        ⟨q95Fiber f (f x), Finset.mem_image_of_mem _ (Finset.mem_univ (f x))⟩ :=
      Subtype.ext hpart
    rw [hsub]
    exact Equiv.symm_apply_apply
      (Equiv.ofBijective
        (fun i => (⟨q95Fiber f i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : fp.parts))
        ⟨fun i j h => q95Fiber_injective f hne (congrArg Subtype.val h),
         fun ⟨B, hB⟩ => by
           rcases Finset.mem_image.mp hB with ⟨i, -, rfl⟩
           exact ⟨i, rfl⟩⟩) (f x)
  right_inv := fun ⟨⟨⟨fp, _⟩, hpP⟩, e⟩ => by
    let f : Fin q → Fin b := fun x =>
      e.symm ⟨fp.part x, fp.part_mem.mpr (Finset.mem_univ x)⟩
    have hfib : ∀ i, q95Fiber f i = (e i).val := by
      intro i
      ext x
      simp only [q95Fiber, Finset.mem_filter, Finset.mem_univ, true_and, f]
      constructor
      · intro hx
        have hEq : (⟨fp.part x, fp.part_mem.mpr (Finset.mem_univ x)⟩ : fp.parts) = e i := by
          simpa using congrArg e hx
        have hval : fp.part x = (e i).val := congrArg Subtype.val hEq
        rw [← hval]
        exact fp.mem_part (Finset.mem_univ x)
      · intro hx
        have hpart : fp.part x = (e i).val :=
          fp.eq_of_mem_parts (fp.part_mem.mpr (Finset.mem_univ x)) (e i).prop
            (fp.mem_part (Finset.mem_univ x)) hx
        have hsub : (⟨fp.part x, fp.part_mem.mpr (Finset.mem_univ x)⟩ : fp.parts) = e i :=
          Subtype.ext hpart
        rw [hsub, Equiv.symm_apply_apply]
    have hfp : q95FinpartitionOfFun f (fun i => hP _ (by rw [hfib i]; exact hpP (e i).val (e i).prop)) = fp := by
      ext B
      simp only [q95FinpartitionOfFun, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        rw [hfib i]
        exact (e i).prop
      · intro hB
        exact ⟨e.symm ⟨B, hB⟩, by rw [hfib, Equiv.apply_symm_apply]⟩
    refine Sigma.ext (Subtype.ext (Subtype.ext hfp)) ?_
    exact q95_equiv_heq (congrArg Finpartition.parts hfp) _ e (fun i => hfib i)

private noncomputable instance q95PartitionsFintype (q b : ℕ) : Fintype (q95Partitions q b) := by
  unfold q95Partitions
  infer_instance

private noncomputable instance q95OddPartitionsFintype (m r : ℕ) :
    Fintype (q95OddPartitions m r) := by
  unfold q95OddPartitions
  infer_instance

private noncomputable instance q95SignedPairsFintype (m r : ℕ) :
    Fintype (q95SignedPairs m r) := by
  unfold q95SignedPairs
  infer_instance

private lemma q95_factorial_mul_card {q b : ℕ} (P : Finset (Fin q) → Prop)
    (hP : ∀ B, P B → B.Nonempty) [DecidablePred P] :
    Nat.factorial b * Fintype.card {p : q95Partitions q b // ∀ block ∈ p.val.parts, P block} =
      Fintype.card {f : Fin q → Fin b // ∀ i, P (q95Fiber f i)} := by
  rw [Fintype.card_congr (q95FunEquivPartition P hP)]
  rw [Fintype.card_sigma]
  have hconst : ∀ p : {p : q95Partitions q b // ∀ block ∈ p.val.parts, P block},
      Fintype.card (Fin b ≃ p.1.1.parts) = Nat.factorial b := by
    intro p
    have hcard : Fintype.card p.1.1.parts = b := by
      rw [Fintype.card_coe, p.1.2]
    have heq : Nonempty (Fin b ≃ p.1.1.parts) :=
      ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])⟩
    rcases heq with ⟨e0⟩
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin b)) e0.symm)]
    rw [Fintype.card_perm, Fintype.card_fin]
  simp only [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private noncomputable def q95S (q b : ℕ) : ℕ :=
  Fintype.card (q95Partitions q b)

private noncomputable def q95T (q b : ℕ) : ℕ :=
  Fintype.card {p : q95Partitions q b // ∀ block ∈ p.val.parts, Odd block.card}

private lemma q95T_eq_oddPartitions_card (m r : ℕ) :
    q95T (m + 2 * r) (2 * r) = Fintype.card (q95OddPartitions m r) := by
  rfl

private lemma q95_factorial_mul_S (q b : ℕ) :
    Nat.factorial b * q95S q b =
      Fintype.card {f : Fin q → Fin b // Function.Surjective f} := by
  classical
  have h1 := q95_factorial_mul_card (q := q) (b := b) (fun B => B.Nonempty) (fun _ h => h)
  have hL : Fintype.card {p : q95Partitions q b // ∀ block ∈ p.val.parts, block.Nonempty} =
      q95S q b := by
    unfold q95S
    refine Fintype.card_congr
      { toFun := Subtype.val
        invFun := fun p => ⟨p, fun B hB => p.val.nonempty_of_mem_parts hB⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
  have hR : Fintype.card {f : Fin q → Fin b // ∀ i, (q95Fiber f i).Nonempty} =
      Fintype.card {f : Fin q → Fin b // Function.Surjective f} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun f => ?_)
    constructor
    · intro h i
      obtain ⟨x, hx⟩ := h i
      simp only [q95Fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨x, hx⟩
    · intro h i
      obtain ⟨x, hx⟩ := h i
      exact ⟨x, by simp [q95Fiber, hx]⟩
  rw [← hL, ← hR]
  exact h1

private lemma q95_factorial_mul_T (q b : ℕ) :
    Nat.factorial b * q95T q b =
      Fintype.card {f : Fin q → Fin b // ∀ i, Odd (q95Fiber f i).card} := by
  exact q95_factorial_mul_card (q := q) (b := b) (fun B => Odd B.card)
    (fun B hB => Finset.card_pos.mp (Nat.pos_of_ne_zero (by rintro h0; rw [h0] at hB; exact Nat.not_odd_zero hB)))

private lemma q95_odd_indicator_sum (q n : ℕ) :
    (2 : ℤ) ^ n * (Nat.factorial n * q95T q n : ℤ) =
      ∑ S : Finset (Fin n), (-1 : ℤ) ^ S.card * ((n : ℤ) - 2 * (S.card : ℤ)) ^ q := by
  have hprod : ∀ f : Fin q → Fin n, ∀ S : Finset (Fin n),
      (∏ x : Fin q, (if f x ∈ S then (-1 : ℤ) else 1)) =
        ∏ i ∈ S, (-1 : ℤ) ^ (q95Fiber f i).card := by
    intro f S
    have hsplit : (∏ x : Fin q, (if f x ∈ S then (-1 : ℤ) else 1)) =
        ∏ i : Fin n, ∏ x ∈ q95Fiber f i, (if f x ∈ S then (-1 : ℤ) else 1) := by
      symm
      exact Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hsplit]
    have hinner : ∀ i : Fin n,
        (∏ x ∈ q95Fiber f i, (if f x ∈ S then (-1 : ℤ) else 1)) =
          if i ∈ S then (-1 : ℤ) ^ (q95Fiber f i).card else 1 := by
      intro i
      have heq : ∀ x ∈ q95Fiber f i,
          (if f x ∈ S then (-1 : ℤ) else 1) = (if i ∈ S then (-1 : ℤ) else 1) := by
        intro x hx
        simp only [q95Fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [hx]
      rw [Finset.prod_congr rfl heq, Finset.prod_const]
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi]
    simp_rw [hinner]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  have hLHS :
      ∑ f : Fin q → Fin n, ∑ S : Finset (Fin n),
        (-1 : ℤ) ^ S.card * (∏ x : Fin q, (if f x ∈ S then (-1 : ℤ) else 1)) =
      (2 : ℤ) ^ n * (Nat.factorial n * q95T q n : ℤ) := by
    have hinner : ∀ f : Fin q → Fin n,
        ∑ S : Finset (Fin n),
          (-1 : ℤ) ^ S.card * (∏ x : Fin q, (if f x ∈ S then (-1 : ℤ) else 1)) =
        if ∀ i, Odd (q95Fiber f i).card then (2 : ℤ) ^ n else 0 := by
      intro f
      simp_rw [hprod f]
      have hpow2 : ∑ S : Finset (Fin n), (-1 : ℤ) ^ S.card * ∏ i ∈ S, (-1 : ℤ) ^ (q95Fiber f i).card =
          ∏ i : Fin n, ((-((-1 : ℤ) ^ (q95Fiber f i).card)) + 1) := by
        rw [Finset.prod_add, Finset.powerset_univ]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
      rw [hpow2]
      by_cases hf : ∀ i, Odd (q95Fiber f i).card
      · rw [ite_eq_left hf]
        have hterm : ∀ i : Fin n, ((-((-1 : ℤ) ^ (q95Fiber f i).card)) + 1) = 2 := by
          intro i
          rw [(hf i).neg_one_pow]
          norm_num
        simp [hterm]
      · rw [ite_eq_right hf]
        have hex : ∃ i, ¬ Odd (q95Fiber f i).card := by
          by_contra hall
          exact hf (fun i => by by_contra hi; exact hall ⟨i, hi⟩)
        obtain ⟨i, hi⟩ := hex
        have heven : Even (q95Fiber f i).card := Nat.not_odd_iff_even.mp hi
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [heven.neg_one_pow]; norm_num)
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
    congr 1
    have hcard := q95_factorial_mul_T q n
    have hfilt : (Finset.univ.filter (fun f : Fin q → Fin n => ∀ i, Odd (q95Fiber f i).card)).card =
        Fintype.card {f : Fin q → Fin n // ∀ i, Odd (q95Fiber f i).card} := by
      rw [Fintype.card_subtype]
    rw [hfilt, ← hcard]
    push_cast
    rfl
  have hRHS :
      ∑ f : Fin q → Fin n, ∑ S : Finset (Fin n),
        (-1 : ℤ) ^ S.card * (∏ x : Fin q, (if f x ∈ S then (-1 : ℤ) else 1)) =
      ∑ S : Finset (Fin n), (-1 : ℤ) ^ S.card * ((n : ℤ) - 2 * (S.card : ℤ)) ^ q := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hps := Fintype.prod_sum (fun (_ : Fin q) (i : Fin n) => if i ∈ S then (-1 : ℤ) else 1)
    rw [← hps]
    have hsum : (∑ i : Fin n, if i ∈ S then (-1 : ℤ) else 1) = (n : ℤ) - 2 * (S.card : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      have h1 : (Finset.univ.filter (fun i : Fin n => i ∈ S)).card = S.card := by
        simp
      have h2 : (Finset.univ.filter (fun i : Fin n => i ∉ S)).card = n - S.card := by
        rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        simp
      rw [h1, h2]
      have hle : S.card ≤ n := by
        simpa using Finset.card_le_univ S
      omega
    simp [hsum]
  rw [← hLHS, hRHS]

private lemma q95_sum_subsets_card {n : ℕ} (g : ℕ → ℤ) :
    ∑ S : Finset (Fin n), g S.card = ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℤ) * g j := by
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))), S.card ∈ Finset.range (n + 1) := by
    intro S _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcongr : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = j), g S.card = g j := by
    intro S hS
    rw [(Finset.mem_filter.mp hS).2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hpow : Finset.univ.filter (fun S : Finset (Fin n) => S.card = j) =
      Finset.powersetCard j (Finset.univ : Finset (Fin n)) := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma q95_succ_mul_choose (n k : ℕ) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k' =>
      simp [Nat.choose_eq_zero_of_lt (show 1 < k' + 1 + 1 by omega)]
  | succ n' ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have h1 := ih k'
      have h2 := ih (k' + 1)
      have h3 : Nat.choose (n' + 1) (k' + 1) = Nat.choose n' k' + Nat.choose n' (k' + 1) :=
        Nat.choose_succ_succ n' k'
      have h4 : Nat.choose (n' + 2) (k' + 2) =
          Nat.choose (n' + 1) (k' + 1) + Nat.choose (n' + 1) (k' + 2) :=
        Nat.choose_succ_succ (n' + 1) (k' + 1)
      calc (n' + 1 + 1) * Nat.choose (n' + 1) (k' + 1)
          = (n' + 1) * (Nat.choose n' k' + Nat.choose n' (k' + 1)) +
              Nat.choose (n' + 1) (k' + 1) := by rw [← h3]; ring
        _ = (n' + 1) * Nat.choose n' k' + (n' + 1) * Nat.choose n' (k' + 1) +
              Nat.choose (n' + 1) (k' + 1) := by ring
        _ = (k' + 1) * Nat.choose (n' + 1) (k' + 1) +
              (k' + 1 + 1) * Nat.choose (n' + 1) (k' + 1 + 1) +
              Nat.choose (n' + 1) (k' + 1) := by rw [h1, h2]
        _ = (k' + 1 + 1) * (Nat.choose (n' + 1) (k' + 1) + Nat.choose (n' + 1) (k' + 2)) := by ring
        _ = (k' + 1 + 1) * Nat.choose (n' + 2) (k' + 2) := by rw [← h4]

private lemma q95T_recurrence (q n : ℕ) :
    (q95T (q + 2) (n + 2) : ℤ) =
      (q95T q n : ℤ) + ((n + 2 : ℤ) ^ 2) * (q95T q (n + 2) : ℤ) := by
  have h1 := q95_odd_indicator_sum (q + 2) (n + 2)
  have h2 := q95_odd_indicator_sum q (n + 2)
  have h3 := q95_odd_indicator_sum q n
  rw [q95_sum_subsets_card (fun j => (-1 : ℤ) ^ j * (((n + 2 : ℕ) : ℤ) - 2 * (j : ℤ)) ^ (q + 2))] at h1
  rw [q95_sum_subsets_card (fun j => (-1 : ℤ) ^ j * (((n + 2 : ℕ) : ℤ) - 2 * (j : ℤ)) ^ q)] at h2
  rw [q95_sum_subsets_card (fun j => (-1 : ℤ) ^ j * ((n : ℤ) - 2 * (j : ℤ)) ^ q)] at h3
  have hdiff :
      (2 : ℤ) ^ (n + 2) * (Nat.factorial (n + 2) * q95T (q + 2) (n + 2) : ℤ) -
        (n + 2 : ℤ) ^ 2 * ((2 : ℤ) ^ (n + 2) * (Nat.factorial (n + 2) * q95T q (n + 2) : ℤ)) =
      4 * ((n + 2 : ℤ) * (n + 1 : ℤ)) *
        ((2 : ℤ) ^ n * (Nat.factorial n * q95T q n : ℤ)) := by
    rw [h1, h2, h3, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have hsplit : ∑ j ∈ Finset.range (n + 3),
        ((Nat.choose (n + 2) j : ℤ) * ((-1 : ℤ) ^ j * (((n + 2 : ℕ) : ℤ) - 2 * j) ^ (q + 2)) -
          (n + 2 : ℤ) ^ 2 * ((Nat.choose (n + 2) j : ℤ) * ((-1 : ℤ) ^ j * (((n + 2 : ℕ) : ℤ) - 2 * j) ^ q))) =
        ∑ i ∈ Finset.range (n + 1),
          4 * ((n + 2 : ℤ) * (n + 1 : ℤ)) *
            ((Nat.choose n i : ℤ) * ((-1 : ℤ) ^ i * ((n : ℤ) - 2 * i) ^ q)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have htop : (Nat.choose (n + 2) (n + 2) : ℤ) * ((-1 : ℤ) ^ (n + 2) * (((n + 2 : ℕ) : ℤ) - 2 * ((n + 2 : ℕ) : ℤ)) ^ (q + 2)) -
          (n + 2 : ℤ) ^ 2 * ((Nat.choose (n + 2) (n + 2) : ℤ) * ((-1 : ℤ) ^ (n + 2) * (((n + 2 : ℕ) : ℤ) - 2 * ((n + 2 : ℕ) : ℤ)) ^ q)) = 0 := by
        push_cast
        ring
      have hbot : (Nat.choose (n + 2) 0 : ℤ) * ((-1 : ℤ) ^ 0 * (((n + 2 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ)) ^ (q + 2)) -
          (n + 2 : ℤ) ^ 2 * ((Nat.choose (n + 2) 0 : ℤ) * ((-1 : ℤ) ^ 0 * (((n + 2 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ)) ^ q)) = 0 := by
        push_cast
        ring
      rw [htop, hbot, add_zero, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hch1 : (n + 1) * Nat.choose n i = (i + 1) * Nat.choose (n + 1) (i + 1) := by
        have := q95_succ_mul_choose n i
        linarith
      have hch2 : (n + 2) * Nat.choose (n + 1) (i + 1) = (n + 1 - i) * Nat.choose (n + 2) (i + 1) := by
        have hsym := Nat.choose_symm (show i + 1 ≤ n + 1 by omega)
        have hsym2 := Nat.choose_symm (show i + 1 ≤ n + 2 by omega)
        have hstep := q95_succ_mul_choose (n + 1) (n - i)
        have heq1 : n + 1 - (i + 1) = n - i := by omega
        have heq2 : n + 2 - (i + 1) = n - i + 1 := by omega
        rw [heq1] at hsym
        rw [heq2] at hsym2
        rw [← hsym, ← hsym2]
        have hsub : n + 1 - i = (n - i) + 1 := by omega
        rw [hsub]
        exact hstep
      have hcomb_nat : (n + 2) * (n + 1) * Nat.choose n i =
          (i + 1) * (n + 1 - i) * Nat.choose (n + 2) (i + 1) := by
        calc (n + 2) * (n + 1) * Nat.choose n i
            = (n + 2) * ((n + 1) * Nat.choose n i) := by ring
          _ = (n + 2) * ((i + 1) * Nat.choose (n + 1) (i + 1)) := by rw [hch1]
          _ = (i + 1) * ((n + 2) * Nat.choose (n + 1) (i + 1)) := by ring
          _ = (i + 1) * ((n + 1 - i) * Nat.choose (n + 2) (i + 1)) := by rw [hch2]
          _ = (i + 1) * (n + 1 - i) * Nat.choose (n + 2) (i + 1) := by ring
      have hcomb : ((n + 2 : ℤ) * (n + 1 : ℤ)) * (Nat.choose n i : ℤ) =
          ((i : ℤ) + 1) * ((n : ℤ) + 1 - (i : ℤ)) * (Nat.choose (n + 2) (i + 1) : ℤ) := by
        have hcast := congrArg (Nat.cast (R := ℤ)) hcomb_nat
        push_cast [Nat.cast_sub (show i ≤ n + 1 by omega)] at hcast
        linarith
      have hbase : (((n + 2 : ℕ) : ℤ) - 2 * ((i + 1 : ℕ) : ℤ)) = (n : ℤ) - 2 * (i : ℤ) := by
        push_cast
        ring
      rw [hbase]
      have hpow_step : (-1 : ℤ) ^ (i + 1) = -((-1 : ℤ) ^ i) := by
        rw [pow_succ]
        ring
      rw [hpow_step]
      have hsq : ((n : ℤ) - 2 * (i : ℤ)) ^ 2 - (n + 2 : ℤ) ^ 2 =
          -4 * (((i : ℤ) + 1) * ((n : ℤ) + 1 - (i : ℤ))) := by
        ring
      calc (Nat.choose (n + 2) (i + 1) : ℤ) * (-((-1 : ℤ) ^ i) * ((n : ℤ) - 2 * i) ^ (q + 2)) -
            (n + 2 : ℤ) ^ 2 * ((Nat.choose (n + 2) (i + 1) : ℤ) * (-((-1 : ℤ) ^ i) * ((n : ℤ) - 2 * i) ^ q))
          = -(Nat.choose (n + 2) (i + 1) : ℤ) * ((-1 : ℤ) ^ i * ((n : ℤ) - 2 * i) ^ q) *
              (((n : ℤ) - 2 * i) ^ 2 - (n + 2 : ℤ) ^ 2) := by ring
        _ = -(Nat.choose (n + 2) (i + 1) : ℤ) * ((-1 : ℤ) ^ i * ((n : ℤ) - 2 * i) ^ q) *
              (-4 * (((i : ℤ) + 1) * ((n : ℤ) + 1 - (i : ℤ)))) := by rw [hsq]
        _ = 4 * (((i : ℤ) + 1) * ((n : ℤ) + 1 - (i : ℤ)) * (Nat.choose (n + 2) (i + 1) : ℤ)) *
              ((-1 : ℤ) ^ i * ((n : ℤ) - 2 * i) ^ q) := by ring
        _ = 4 * (((n + 2 : ℤ) * (n + 1 : ℤ)) * (Nat.choose n i : ℤ)) *
              ((-1 : ℤ) ^ i * ((n : ℤ) - 2 * i) ^ q) := by rw [← hcomb]
        _ = 4 * ((n + 2 : ℤ) * (n + 1 : ℤ)) *
              ((Nat.choose n i : ℤ) * ((-1 : ℤ) ^ i * ((n : ℤ) - 2 * i) ^ q)) := by ring
    exact hsplit
  have hfac : (Nat.factorial (n + 2) : ℤ) = (n + 2 : ℤ) * (n + 1 : ℤ) * (Nat.factorial n : ℤ) := by
    have : Nat.factorial (n + 2) = (n + 2) * (n + 1) * Nat.factorial n := by
      rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
    exact_mod_cast this
  have hpos : (2 : ℤ) ^ (n + 2) * (Nat.factorial (n + 2) : ℤ) ≠ 0 := by
    positivity
  apply mul_left_cancel₀ hpos
  have hpow2 : (2 : ℤ) ^ (n + 2) = 4 * (2 : ℤ) ^ n := by
    rw [pow_add]
    norm_num
    ring
  calc (2 : ℤ) ^ (n + 2) * (Nat.factorial (n + 2) : ℤ) * (q95T (q + 2) (n + 2) : ℤ)
      = (2 : ℤ) ^ (n + 2) * (Nat.factorial (n + 2) * q95T (q + 2) (n + 2) : ℤ) := by ring
    _ = (n + 2 : ℤ) ^ 2 * ((2 : ℤ) ^ (n + 2) * (Nat.factorial (n + 2) * q95T q (n + 2) : ℤ)) +
        4 * ((n + 2 : ℤ) * (n + 1 : ℤ)) * ((2 : ℤ) ^ n * (Nat.factorial n * q95T q n : ℤ)) := by
        linarith
    _ = (2 : ℤ) ^ (n + 2) * (Nat.factorial (n + 2) : ℤ) *
        ((q95T q n : ℤ) + (n + 2 : ℤ) ^ 2 * (q95T q (n + 2) : ℤ)) := by
        rw [hfac, hpow2]
        ring

private lemma q95_surj_heq {q b : ℕ} {y1 y2 : Fin (b + 1)} (hy : y1 = y2)
    (g1 : {g : Fin q → {z : Fin (b + 1) // z ≠ y1} // Function.Surjective g})
    (g2 : {g : Fin q → {z : Fin (b + 1) // z ≠ y2} // Function.Surjective g})
    (hg : ∀ x, (g1.1 x).val = (g2.1 x).val) : HEq g1 g2 := by
  subst hy
  exact heq_of_eq (Subtype.ext (funext fun x => Subtype.ext (hg x)))

private lemma q95Surj_recurrence (q b : ℕ) :
    Fintype.card {f : Fin (q + 1) → Fin (b + 1) // Function.Surjective f} =
      (b + 1) * Fintype.card {f : Fin q → Fin b // Function.Surjective f} +
      (b + 1) * Fintype.card {f : Fin q → Fin (b + 1) // Function.Surjective f} := by
  classical
  let P : {f : Fin (q + 1) → Fin (b + 1) // Function.Surjective f} → Prop :=
    fun f => Function.Surjective (fun x : Fin q => f.1 x.castSucc)
  have hsplit :
      Fintype.card {f : Fin (q + 1) → Fin (b + 1) // Function.Surjective f} =
        Fintype.card {f : {f : Fin (q + 1) → Fin (b + 1) // Function.Surjective f} // ¬ P f} +
        Fintype.card {f : {f : Fin (q + 1) → Fin (b + 1) // Function.Surjective f} // P f} := by
    have h1 := Fintype.card_subtype_compl P
    have h2 := Fintype.card_subtype_le P
    omega
  rw [hsplit]
  congr 1
  · have he1 : {f : {f : Fin (q + 1) → Fin (b + 1) // Function.Surjective f} // ¬ P f} ≃
        Σ y : Fin (b + 1), {g : Fin q → {z : Fin (b + 1) // z ≠ y} // Function.Surjective g} :=
      { toFun := fun ⟨⟨f, hf⟩, hnot⟩ =>
          let y := f (Fin.last q)
          have hmiss : ∀ x : Fin q, f x.castSucc ≠ y := by
            intro x hx
            apply hnot
            intro z
            obtain ⟨w, hw⟩ := hf z
            revert hw
            refine Fin.lastCases (fun hw' => ⟨x, hx.trans hw'⟩) (fun u hw' => ⟨u, hw'⟩) w
          ⟨y, ⟨fun x => ⟨f x.castSucc, hmiss x⟩, fun ⟨z, hz⟩ => by
            obtain ⟨w, hw⟩ := hf z
            revert hw
            refine Fin.lastCases (fun hw' => False.elim (hz hw'.symm))
              (fun u hw' => ⟨u, Subtype.ext hw'⟩) w⟩⟩
        invFun := fun ⟨y, ⟨g, hg⟩⟩ =>
          let f : Fin (q + 1) → Fin (b + 1) :=
            Fin.snoc (α := fun _ => Fin (b + 1)) (fun x => (g x).val) y
          have hf : Function.Surjective f := by
            intro z
            by_cases hz : z = y
            · exact ⟨Fin.last q, by simp [f, hz]⟩
            · obtain ⟨x, hx⟩ := hg ⟨z, hz⟩
              exact ⟨x.castSucc, by simp [f, Fin.snoc_castSucc, congrArg Subtype.val hx]⟩
          have hnot : ¬ Function.Surjective (fun x : Fin q => f x.castSucc) := by
            intro hsurj
            obtain ⟨x, hx⟩ := hsurj y
            simp only [f, Fin.snoc_castSucc] at hx
            exact (g x).prop hx
          ⟨⟨f, hf⟩, hnot⟩
        left_inv := fun ⟨⟨f, hf⟩, hnot⟩ => by
          apply Subtype.ext
          apply Subtype.ext
          funext w
          refine Fin.lastCases ?_ (fun u => ?_) w
          · simp [Fin.snoc_last]
          · simp [Fin.snoc_castSucc]
        right_inv := fun ⟨y, ⟨g, hg⟩⟩ => by
          have hylast :
              Fin.snoc (α := fun _ => Fin (b + 1)) (fun x => (g x).val) y (Fin.last q) = y := by
            simp
          refine Sigma.ext hylast ?_
          exact q95_surj_heq hylast _ ⟨g, hg⟩ (fun x => by simp [Fin.snoc_castSucc]) }
    rw [Fintype.card_congr he1, Fintype.card_sigma]
    have hconst : ∀ y : Fin (b + 1),
        Fintype.card {g : Fin q → {z : Fin (b + 1) // z ≠ y} // Function.Surjective g} =
          Fintype.card {g : Fin q → Fin b // Function.Surjective g} := by
      intro y
      have hcard : Fintype.card {z : Fin (b + 1) // z ≠ y} = b := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
        omega
      let e : {z : Fin (b + 1) // z ≠ y} ≃ Fin b :=
        Fintype.equivOfCardEq (by rw [hcard, Fintype.card_fin])
      refine Fintype.card_congr
        { toFun := fun ⟨g, hg⟩ => ⟨e ∘ g, e.surjective.comp hg⟩
          invFun := fun ⟨g, hg⟩ => ⟨e.symm ∘ g, e.symm.surjective.comp hg⟩
          left_inv := fun ⟨g, _⟩ => by apply Subtype.ext; funext x; simp
          right_inv := fun ⟨g, _⟩ => by apply Subtype.ext; funext x; simp }
    simp [hconst]
  · have he2 : {f : {f : Fin (q + 1) → Fin (b + 1) // Function.Surjective f} // P f} ≃
        Fin (b + 1) × {g : Fin q → Fin (b + 1) // Function.Surjective g} :=
      { toFun := fun ⟨⟨f, _⟩, hP⟩ => ⟨f (Fin.last q), ⟨fun x => f x.castSucc, hP⟩⟩
        invFun := fun ⟨y, ⟨g, hg⟩⟩ =>
          let f : Fin (q + 1) → Fin (b + 1) := Fin.snoc (α := fun _ => Fin (b + 1)) g y
          have hP : Function.Surjective (fun x : Fin q => f x.castSucc) := by
            simpa [f, Fin.snoc_castSucc] using hg
          have hf : Function.Surjective f := fun z =>
            let ⟨x, hx⟩ := hP z
            ⟨x.castSucc, hx⟩
          ⟨⟨f, hf⟩, hP⟩
        left_inv := fun ⟨⟨f, _⟩, _⟩ => by
          apply Subtype.ext
          apply Subtype.ext
          funext w
          refine Fin.lastCases ?_ (fun u => ?_) w
          · simp [Fin.snoc_last]
          · simp [Fin.snoc_castSucc]
        right_inv := fun ⟨y, ⟨g, _⟩⟩ => by
          ext
          · simp [Fin.snoc_last]
          · simp [Fin.snoc_castSucc] }
    rw [Fintype.card_congr he2, Fintype.card_prod, Fintype.card_fin]

private lemma q95S_recurrence (q b : ℕ) :
    q95S (q + 1) (b + 1) = q95S q b + (b + 1) * q95S q (b + 1) := by
  have h1 := q95_factorial_mul_S (q + 1) (b + 1)
  have h2 := q95_factorial_mul_S q b
  have h3 := q95_factorial_mul_S q (b + 1)
  have hrec := q95Surj_recurrence q b
  rw [← h1, ← h2, ← h3] at hrec
  have hfac : Nat.factorial (b + 1) = (b + 1) * Nat.factorial b := Nat.factorial_succ b
  have hpos : 0 < Nat.factorial (b + 1) := Nat.factorial_pos (b + 1)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc Nat.factorial (b + 1) * q95S (q + 1) (b + 1)
      = (b + 1) * (Nat.factorial b * q95S q b) +
          (b + 1) * (Nat.factorial (b + 1) * q95S q (b + 1)) := hrec
    _ = ((b + 1) * Nat.factorial b) * q95S q b +
          Nat.factorial (b + 1) * ((b + 1) * q95S q (b + 1)) := by ring
    _ = Nat.factorial (b + 1) * (q95S q b + (b + 1) * q95S q (b + 1)) := by rw [← hfac]; ring

private lemma q95S_zero_zero : q95S 0 0 = 1 := by
  have h := q95_factorial_mul_S 0 0
  have hsurj : Fintype.card {f : Fin 0 → Fin 0 // Function.Surjective f} = 1 := by
    have : Unique {f : Fin 0 → Fin 0 // Function.Surjective f} :=
      { default := ⟨Fin.elim0, fun x => Fin.elim0 x⟩
        uniq := fun ⟨f, _⟩ => Subtype.ext (funext fun x => Fin.elim0 x) }
    exact Fintype.card_unique
  rw [Nat.factorial_zero, one_mul, hsurj] at h
  exact h

private lemma q95S_succ_zero (q : ℕ) : q95S (q + 1) 0 = 0 := by
  have h := q95_factorial_mul_S (q + 1) 0
  have hempty : IsEmpty {f : Fin (q + 1) → Fin 0 // Function.Surjective f} :=
    ⟨fun ⟨f, _⟩ => Fin.elim0 (f 0)⟩
  rw [Nat.factorial_zero, one_mul, Fintype.card_eq_zero] at h
  exact h

private lemma q95S_self (r : ℕ) : q95S r r = 1 := by
  have h := q95_factorial_mul_S r r
  have hbij : Fintype.card {f : Fin r → Fin r // Function.Surjective f} = Nat.factorial r := by
    have he : {f : Fin r → Fin r // Function.Surjective f} ≃ Equiv.Perm (Fin r) :=
      { toFun := fun ⟨f, hf⟩ => Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hf, hf⟩
        invFun := fun e => ⟨e, e.surjective⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun e => by ext x; rfl }
    rw [Fintype.card_congr he, Fintype.card_perm, Fintype.card_fin]
  rw [hbij] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos r) (by simpa using h)

private noncomputable def q95C (m r : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (m + 1),
    (-1 : ℤ) ^ k * (q95S (k + r) r : ℤ) * (q95S (m - k + r) r : ℤ)

private noncomputable def q95R (m r : ℕ) : ℤ :=
  (2 : ℤ) ^ m * q95C m r

private lemma q95C_recurrence (m r : ℕ) :
    q95C (m + 2) (r + 1) - ((r + 1 : ℤ) ^ 2) * q95C m (r + 1) = q95C (m + 2) r := by
  let a : ℕ → ℤ := fun k => (q95S (k + (r + 1)) (r + 1) : ℤ)
  let b : ℕ → ℤ := fun k => (q95S (k + r) r : ℤ)
  let ap : ℕ → ℤ := fun k => if k = 0 then 0 else a (k - 1)
  have hab : ∀ k : ℕ, b k = a k - (r + 1 : ℤ) * ap k := by
    intro k
    cases k with
    | zero =>
      simp only [b, a, ap, zero_add, ↓reduceIte, mul_zero, sub_zero, q95S_self]
    | succ k' =>
      simp only [b, a, ap, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hrec := q95S_recurrence (k' + (r + 1)) r
      have h1 : k' + (r + 1) + 1 = k' + 1 + (r + 1) := by omega
      have h2 : k' + (r + 1) = k' + 1 + r := by omega
      rw [h1] at hrec
      have hcast : (q95S (k' + 1 + (r + 1)) (r + 1) : ℤ) =
          (q95S (k' + 1 + r) r : ℤ) + (r + 1 : ℤ) * (q95S (k' + (r + 1)) (r + 1) : ℤ) := by
        rw [← h2]
        exact_mod_cast hrec
      linarith
  have hC_r : q95C (m + 2) r =
      ∑ k ∈ Finset.range (m + 3), (-1 : ℤ) ^ k * b k * b (m + 2 - k) := by
    rfl
  rw [hC_r]
  have hexpand : ∑ k ∈ Finset.range (m + 3), (-1 : ℤ) ^ k * b k * b (m + 2 - k) =
      (∑ k ∈ Finset.range (m + 3), (-1 : ℤ) ^ k * a k * a (m + 2 - k)) -
      (r + 1 : ℤ) * (∑ k ∈ Finset.range (m + 3), (-1 : ℤ) ^ k * a k * ap (m + 2 - k)) -
      (r + 1 : ℤ) * (∑ k ∈ Finset.range (m + 3), (-1 : ℤ) ^ k * ap k * a (m + 2 - k)) +
      (r + 1 : ℤ) ^ 2 * (∑ k ∈ Finset.range (m + 3), (-1 : ℤ) ^ k * ap k * ap (m + 2 - k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hab k, hab (m + 2 - k)]
    ring
  rw [hexpand]
  have hcross :
      (∑ k ∈ Finset.range (m + 3), (-1 : ℤ) ^ k * a k * ap (m + 2 - k)) +
      (∑ k ∈ Finset.range (m + 3), (-1 : ℤ) ^ k * ap k * a (m + 2 - k)) = 0 := by
    have hS1 : ∑ k ∈ Finset.range (m + 3), (-1 : ℤ) ^ k * a k * ap (m + 2 - k) =
        ∑ k ∈ Finset.range (m + 2), (-1 : ℤ) ^ k * a k * a (m + 1 - k) := by
      rw [Finset.sum_range_succ]
      have hlast : ap (m + 2 - (m + 2)) = 0 := by simp [ap]
      rw [hlast, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hne : m + 2 - k ≠ 0 := by omega
      have hsub : m + 2 - k - 1 = m + 1 - k := by omega
      simp [ap, hne, hsub]
    have hS2 : ∑ k ∈ Finset.range (m + 3), (-1 : ℤ) ^ k * ap k * a (m + 2 - k) =
        - ∑ j ∈ Finset.range (m + 2), (-1 : ℤ) ^ j * a j * a (m + 1 - j) := by
      rw [Finset.sum_range_succ']
      have hzero : ap 0 = 0 := by simp [ap]
      rw [hzero, mul_zero, zero_mul, add_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub : m + 2 - (j + 1) = m + 1 - j := by omega
      simp only [ap, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hsub, pow_succ]
      ring
    rw [hS1, hS2]
    ring
  have hcross' :
      (r + 1 : ℤ) * (∑ k ∈ Finset.range (m + 3), (-1 : ℤ) ^ k * a k * ap (m + 2 - k)) +
      (r + 1 : ℤ) * (∑ k ∈ Finset.range (m + 3), (-1 : ℤ) ^ k * ap k * a (m + 2 - k)) = 0 := by
    rw [← mul_add, hcross, mul_zero]
  have hquad :
      ∑ k ∈ Finset.range (m + 3), (-1 : ℤ) ^ k * ap k * ap (m + 2 - k) =
        - q95C m (r + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hlast : ap (m + 2 - (m + 2)) = 0 := by simp [ap]
    have hzero : ap 0 = 0 := by simp [ap]
    rw [hlast, hzero, mul_zero, mul_zero, zero_mul, add_zero, add_zero]
    unfold q95C
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne : m + 2 - (j + 1) ≠ 0 := by omega
    have hsub : m + 2 - (j + 1) - 1 = m - j := by omega
    simp only [ap, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hne, hsub, pow_succ, a]
    ring
  have hmain : ∑ k ∈ Finset.range (m + 3), (-1 : ℤ) ^ k * a k * a (m + 2 - k) = q95C (m + 2) (r + 1) := rfl
  rw [hmain, hquad]
  linarith

private lemma q95R_recurrence (m r : ℕ) :
    q95R (m + 2) (r + 1) = q95R (m + 2) r + (2 * (r + 1 : ℤ)) ^ 2 * q95R m (r + 1) := by
  unfold q95R
  have h := q95C_recurrence m r
  have hpow : (2 : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ m := by
    rw [pow_add]
    norm_num
    ring
  calc (2 : ℤ) ^ (m + 2) * q95C (m + 2) (r + 1)
      = (2 : ℤ) ^ (m + 2) * (q95C (m + 2) r + (r + 1 : ℤ) ^ 2 * q95C m (r + 1)) := by
        congr 1; linarith
    _ = (2 : ℤ) ^ (m + 2) * q95C (m + 2) r +
        (2 * (r + 1 : ℤ)) ^ 2 * ((2 : ℤ) ^ m * q95C m (r + 1)) := by
        rw [hpow]
        ring

private lemma q95T_zero_zero : q95T 0 0 = 1 := by
  have h := q95_factorial_mul_T 0 0
  have hcard : Fintype.card {f : Fin 0 → Fin 0 // ∀ i, Odd (q95Fiber f i).card} = 1 := by
    have : Unique {f : Fin 0 → Fin 0 // ∀ i, Odd (q95Fiber f i).card} :=
      { default := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
        uniq := fun ⟨f, _⟩ => Subtype.ext (funext fun x => Fin.elim0 x) }
    exact Fintype.card_unique
  rw [Nat.factorial_zero, one_mul, hcard] at h
  exact h

private lemma q95T_succ_zero (q : ℕ) : q95T (q + 1) 0 = 0 := by
  have h := q95_factorial_mul_T (q + 1) 0
  have hempty : IsEmpty {f : Fin (q + 1) → Fin 0 // ∀ i, Odd (q95Fiber f i).card} :=
    ⟨fun ⟨f, _⟩ => Fin.elim0 (f 0)⟩
  rw [Nat.factorial_zero, one_mul, Fintype.card_eq_zero] at h
  exact h

private lemma q95T_self (n : ℕ) : q95T n n = 1 := by
  have h := q95_factorial_mul_T n n
  have hcard : Fintype.card {f : Fin n → Fin n // ∀ i, Odd (q95Fiber f i).card} = Nat.factorial n := by
    have he : {f : Fin n → Fin n // ∀ i, Odd (q95Fiber f i).card} ≃ Equiv.Perm (Fin n) :=
      { toFun := fun ⟨f, hf⟩ =>
          have hsurj : Function.Surjective f := fun i => by
            have hpos : 0 < (q95Fiber f i).card :=
              Nat.pos_of_ne_zero (by rintro h0; have hi := hf i; rw [h0] at hi; exact Nat.not_odd_zero hi)
            obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
            simp only [q95Fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact ⟨x, hx⟩
          Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
        invFun := fun e =>
          ⟨e, fun i => by
            have hfib : q95Fiber e i = {e.symm i} := by
              ext x
              simp [q95Fiber, ← Equiv.eq_symm_apply]
            rw [hfib, Finset.card_singleton]
            exact odd_one⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun e => by ext x; rfl }
    rw [Fintype.card_congr he, Fintype.card_perm, Fintype.card_fin]
  rw [hcard] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) (by simpa using h)

private lemma q95T_odd_even (m r : ℕ) (hm : Odd m) : q95T (m + 2 * r) (2 * r) = 0 := by
  have h := q95_factorial_mul_T (m + 2 * r) (2 * r)
  have hempty : IsEmpty {f : Fin (m + 2 * r) → Fin (2 * r) // ∀ i, Odd (q95Fiber f i).card} := by
    refine ⟨fun ⟨f, hf⟩ => ?_⟩
    have hsum : ∑ i : Fin (2 * r), (q95Fiber f i).card = m + 2 * r := by
      have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa [q95Fiber, Finset.card_univ, Fintype.card_fin] using this.symm
    have hmod : (∑ i : Fin (2 * r), (q95Fiber f i).card) % 2 = 0 := by
      have h1 : ∑ i : Fin (2 * r), (q95Fiber f i).card % 2 = 2 * r := by
        have hodd : ∀ i : Fin (2 * r), (q95Fiber f i).card % 2 = 1 :=
          fun i => Nat.odd_iff.mp (hf i)
        simp [hodd]
      rw [Finset.sum_nat_mod, h1]
      omega
    rw [hsum] at hmod
    rcases hm with ⟨k, rfl⟩
    omega
  rw [Fintype.card_eq_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.factorial_ne_zero (2 * r))

private lemma q95R_zero_r (m : ℕ) : q95R m 0 = if m = 0 then 1 else 0 := by
  cases m with
  | zero =>
    simp [q95R, q95C, q95S_zero_zero]
  | succ m' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, q95R, q95C]
    have hzero : ∀ k ∈ Finset.range (m' + 2),
        (-1 : ℤ) ^ k * (q95S (k + 0) 0 : ℤ) * (q95S (m' + 1 - k + 0) 0 : ℤ) = 0 := by
      intro k _
      cases k with
      | zero =>
        simp [q95S_succ_zero]
      | succ k' =>
        simp [q95S_succ_zero]
    rw [Finset.sum_eq_zero hzero, mul_zero]

private lemma q95R_m_zero (r : ℕ) : q95R 0 r = 1 := by
  simp [q95R, q95C, q95S_self]

private lemma q95R_one (r : ℕ) : q95R 1 r = 0 := by
  unfold q95R q95C
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  ring

private lemma q95T_eq_q95R (m r : ℕ) :
    (q95T (m + 2 * r) (2 * r) : ℤ) = q95R m r := by
  induction r generalizing m with
  | zero =>
    rw [q95R_zero_r]
    cases m with
    | zero =>
      simp [q95T_zero_zero]
    | succ m' =>
      simp [q95T_succ_zero]
  | succ r' ihr =>
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      match m with
      | 0 =>
        rw [zero_add, q95T_self, q95R_m_zero]
        rfl
      | 1 =>
        rw [q95T_odd_even 1 (r' + 1) odd_one, q95R_one]
        rfl
      | m' + 2 =>
        have hT := q95T_recurrence (m' + 2 * r' + 2) (2 * r')
        have hR := q95R_recurrence m' r'
        have heq1 : m' + 2 * r' + 2 + 2 = m' + 2 + 2 * (r' + 1) := by omega
        have heq2 : 2 * r' + 2 = 2 * (r' + 1) := by omega
        have heq3 : m' + 2 * r' + 2 = m' + 2 + 2 * r' := by omega
        have heq4 : m' + 2 * r' + 2 = m' + 2 * (r' + 1) := by omega
        rw [heq1, heq2] at hT
        rw [hT, hR]
        have hih1 : (q95T (m' + 2 * r' + 2) (2 * r') : ℤ) = q95R (m' + 2) r' := by
          rw [heq3]
          exact ihr (m' + 2)
        have hih2 : (q95T (m' + 2 * r' + 2) (2 * (r' + 1)) : ℤ) = q95R m' (r' + 1) := by
          rw [heq4]
          exact ihm m' (by omega)
        rw [hih1, hih2]
        push_cast
        ring

private lemma q95_sum_signs (m r : ℕ) :
    ∑ x : q95SignedPairs m r, q95Sign x = q95R m r := by
  unfold q95SignedPairs q95Sign q95R q95C
  rw [Fintype.sum_sigma]
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    ∑ _ : q95Partitions (k + r) r × q95Partitions (m - k + r) r × (Fin m → Bool), (-1 : ℤ) ^ k)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  unfold q95S
  push_cast
  ring

private lemma q95_card_pos_eq (m r : ℕ) :
    Fintype.card {x : q95SignedPairs m r // Even x.1.val} =
      Fintype.card ({x : q95SignedPairs m r // Odd x.1.val} ⊕ q95OddPartitions m r) := by
  classical
  have hsum_split :
      ∑ x : q95SignedPairs m r, q95Sign x =
        (Fintype.card {x : q95SignedPairs m r // Even x.1.val} : ℤ) -
        (Fintype.card {x : q95SignedPairs m r // Odd x.1.val} : ℤ) := by
    have hterm : ∀ x : q95SignedPairs m r,
        q95Sign x = if Even x.1.val then 1 else -1 := by
      intro x
      unfold q95Sign
      by_cases hx : Even x.1.val
      · rw [ite_eq_left hx, hx.neg_one_pow]
      · rw [ite_eq_right hx, (Nat.not_even_iff_odd.mp hx).neg_one_pow]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have h1 : (Finset.univ.filter (fun x : q95SignedPairs m r => Even x.1.val)).card =
        Fintype.card {x : q95SignedPairs m r // Even x.1.val} := by
      rw [Fintype.card_subtype]
    have h2 : (Finset.univ.filter (fun x : q95SignedPairs m r => ¬ Even x.1.val)).card =
        Fintype.card {x : q95SignedPairs m r // Odd x.1.val} := by
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp [Nat.not_even_iff_odd]
    rw [h1, h2]
    ring
  have hmain : (Fintype.card (q95OddPartitions m r) : ℤ) =
      (Fintype.card {x : q95SignedPairs m r // Even x.1.val} : ℤ) -
      (Fintype.card {x : q95SignedPairs m r // Odd x.1.val} : ℤ) := by
    rw [← q95T_eq_oddPartitions_card, q95T_eq_q95R, ← q95_sum_signs, hsum_split]
  rw [Fintype.card_sum]
  omega

theorem wishpool_solution : wishpool_target_prop := by
  intro m r
  classical
  let e : {x : q95SignedPairs m r // Even x.1.val} ≃
      {x : q95SignedPairs m r // Odd x.1.val} ⊕ q95OddPartitions m r :=
    Fintype.equivOfCardEq (q95_card_pos_eq m r)
  let inv : q95SignedPairs m r → q95SignedPairs m r := fun x =>
    if hx : Even x.1.val then
      match e ⟨x, hx⟩ with
      | Sum.inl y => y.val
      | Sum.inr _ => x
    else
      (e.symm (Sum.inl ⟨x, Nat.not_even_iff_odd.mp hx⟩)).val
  refine ⟨inv, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : Even x.1.val
    · simp only [inv, dite_eq_left hx]
      cases he : e ⟨x, hx⟩ with
      | inl y =>
        have hnot : ¬ Even y.val.1.val := Nat.not_even_iff_odd.mpr y.prop
        simp only [dite_eq_right hnot]
        have hy : (⟨y.val, Nat.not_even_iff_odd.mp hnot⟩ : {z : q95SignedPairs m r // Odd z.1.val}) = y :=
          Subtype.ext rfl
        rw [hy, ← he, Equiv.symm_apply_apply]
      | inr z =>
        simp only [dite_eq_left hx, he]
    · simp only [inv, dite_eq_right hx]
      set p := e.symm (Sum.inl ⟨x, Nat.not_even_iff_odd.mp hx⟩)
      simp only [dite_eq_left p.prop]
      have hp : e p = Sum.inl ⟨x, Nat.not_even_iff_odd.mp hx⟩ := Equiv.apply_symm_apply e _
      rw [hp]
  · intro x hne
    by_cases hx : Even x.1.val
    · simp only [inv, dite_eq_left hx] at hne ⊢
      cases he : e ⟨x, hx⟩ with
      | inl y =>
        simp only [q95Sign, hx.neg_one_pow, y.prop.neg_one_pow]
      | inr z =>
        rw [he] at hne
        exact False.elim (hne rfl)
    · simp only [inv, dite_eq_right hx]
      set p := e.symm (Sum.inl ⟨x, Nat.not_even_iff_odd.mp hx⟩)
      simp only [q95Sign, p.prop.neg_one_pow, (Nat.not_even_iff_odd.mp hx).neg_one_pow]
      norm_num
  · intro x hfix
    by_cases hx : Even x.1.val
    · simp only [q95Sign, hx.neg_one_pow]
    · simp only [inv, dite_eq_right hx] at hfix
      have hev : Even x.1.val := hfix ▸ (e.symm (Sum.inl ⟨x, Nat.not_even_iff_odd.mp hx⟩)).prop
      exact False.elim (hx hev)
  · refine ⟨{
      toFun := fun y =>
        ⟨(e.symm (Sum.inr y)).val, by
          set p := e.symm (Sum.inr y)
          have hp : e ⟨p.val, p.prop⟩ = Sum.inr y := Equiv.apply_symm_apply e _
          simp only [inv, dite_eq_left p.prop, hp]⟩
      invFun := fun ⟨x, hfix⟩ =>
        have hx : Even x.1.val := by
          by_contra hnot
          simp only [inv, dite_eq_right hnot] at hfix
          exact hnot (hfix ▸ (e.symm (Sum.inl ⟨x, Nat.not_even_iff_odd.mp hnot⟩)).prop)
        match he : e ⟨x, hx⟩ with
        | Sum.inl y =>
          False.elim (by
            simp only [inv, dite_eq_left hx, he] at hfix
            exact Nat.not_even_iff_odd.mpr y.prop (hfix.symm ▸ hx))
        | Sum.inr z => z
      left_inv := fun y => by
        simp only []
        set p := e.symm (Sum.inr y)
        have hp : e ⟨p.val, p.prop⟩ = Sum.inr y := Equiv.apply_symm_apply e _
        split
        next he =>
          rw [hp] at he
          cases he
        next z he =>
          rw [hp] at he
          exact Sum.inr.inj he.symm
      right_inv := fun ⟨x, hfix⟩ => by
        apply Subtype.ext
        simp only []
        have hx : Even x.1.val := by
          by_contra hnot
          simp only [inv, dite_eq_right hnot] at hfix
          exact hnot (hfix ▸ (e.symm (Sum.inl ⟨x, Nat.not_even_iff_odd.mp hnot⟩)).prop)
        split
        next y he =>
          exfalso
          simp only [inv, dite_eq_left hx, he] at hfix
          exact Nat.not_even_iff_odd.mpr y.prop (hfix.symm ▸ hx)
        next z he =>
          have h1 : e.symm (Sum.inr z) = ⟨x, hx⟩ := by
            rw [← he, Equiv.symm_apply_apply]
          exact congrArg Subtype.val h1 }⟩
