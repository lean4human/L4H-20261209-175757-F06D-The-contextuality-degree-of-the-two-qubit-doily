import Target

open Finset

private def reducePhase : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) _

private def cross (u v : PauliLabel 2) : ZMod 4 :=
  ∑ j : Fin 2, ((u j).2.val : ZMod 4) * ((v j).1.val : ZMod 4)

private lemma twice_cross {u v : PauliLabel 2} (h : symplecticPair u v = 0) :
    2 * cross u v = 2 * cross v u := by
  have hs : ∀ a b : ZMod 4, reducePhase a + reducePhase b = 0 → 2*a = 2*b := by decide
  apply hs
  simp only [cross, map_sum, map_mul, map_natCast, ZMod.natCast_zmod_val]
  rw [← Finset.sum_add_distrib]
  convert h using 1
  exact sum_congr rfl fun j _ => by ring

private lemma crossings_perm {l m : List (PauliLabel 2)} (h : l.Perm m)
    (hc : ∀ u ∈ l, ∀ v ∈ l, symplecticPair u v = 0) :
    2 * pauliCrossings l = 2 * pauliCrossings m := by
  induction h with
  | nil => rfl
  | @cons a l₁ l₂ h ih =>
    have hi := ih (fun u hu v hv => hc u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
    change 2 * ((l₁.map (cross a)).sum + pauliCrossings l₁) =
      2 * ((l₂.map (cross a)).sum + pauliCrossings l₂)
    rw [(h.map (cross a)).sum_eq, mul_add, mul_add, hi]
  | swap a b l =>
    change 2 * (cross b a + (l.map (cross b)).sum + ((l.map (cross a)).sum + pauliCrossings l)) =
      2 * (cross a b + (l.map (cross a)).sum + ((l.map (cross b)).sum + pauliCrossings l))
    have hs := twice_cross (hc b (by simp) a (by simp))
    linear_combination hs
  | trans h₁ h₂ ih₁ ih₂ =>
    refine (ih₁ hc).trans (ih₂ ?_)
    intro u hu v hv
    exact hc u (h₁.mem_iff.mpr hu) v (h₁.mem_iff.mpr hv)

-- The two coordinates enumerate X and Z exponents in the admitted representative.
private def bits : Fin 4 → ZMod 2 × ZMod 2 :=
  ![(0,0), (1,0), (0,1), (1,1)]

private def label (p q : Fin 4) : PauliLabel 2 := ![bits p, bits q]

-- These rows are the line numbers 1 through 15 in the source table, in order.
private def lineWords : Fin 15 → List (PauliLabel 2) :=
  ![[label 1 0, label 0 1, label 1 1],
    [label 1 0, label 0 2, label 1 2],
    [label 1 0, label 0 3, label 1 3],
    [label 2 0, label 0 1, label 2 1],
    [label 2 0, label 0 2, label 2 2],
    [label 2 0, label 0 3, label 2 3],
    [label 3 0, label 0 1, label 3 1],
    [label 3 0, label 0 2, label 3 2],
    [label 3 0, label 0 3, label 3 3],
    [label 1 1, label 2 2, label 3 3],
    [label 1 1, label 3 2, label 2 3],
    [label 2 1, label 1 2, label 3 3],
    [label 2 1, label 3 2, label 1 3],
    [label 3 1, label 1 2, label 2 3],
    [label 3 1, label 2 2, label 1 3]]

private def lines (i : Fin 15) : Finset (PauliLabel 2) := (lineWords i).toFinset

private def signList (i : Fin 15) : ZMod 2 :=
  if (∑ v ∈ lines i, ∑ j : Fin 2, ((v j).1.val : ZMod 4) * ((v j).2.val : ZMod 4)) +
      2 * pauliCrossings (lineWords i) = 2 then 1 else 0

private theorem lines_nodup : ∀ i, (lineWords i).Nodup := by decide

private theorem lines_commute : ∀ i, ∀ u ∈ lines i, ∀ v ∈ lines i, symplecticPair u v = 0 := by
  decide

private theorem sign_correct (i : Fin 15) : pauliSign (lines i) = signList i := by
  have hp : (lines i).toList.Perm (lineWords i) := List.toFinset_toList (lines_nodup i)
  have hc : ∀ u ∈ (lines i).toList, ∀ v ∈ (lines i).toList, symplecticPair u v = 0 := by
    intro u hu v hv
    exact lines_commute i u (Finset.mem_toList.mp hu) v (Finset.mem_toList.mp hv)
  simp only [pauliSign, signList, crossings_perm hp hc]

private theorem enumeration : (univ.image lines) = isotropicLines 2 := by decide
private theorem line_injective : Function.Injective lines := by decide

private def grids : Fin 10 → Finset (Fin 15) :=
  ![{0,1,3,4,9,11}, {0,1,6,7,10,13}, {0,2,3,5,10,12},
    {0,2,6,8,9,14}, {1,2,4,5,13,14}, {1,2,7,8,11,12},
    {3,4,6,7,12,14}, {3,5,6,8,11,13}, {4,5,7,8,9,10}, {9,10,11,12,13,14}]

private theorem grid_sign_odd : ∀ g, ∑ i ∈ grids g, signList i = 1 := by decide

private theorem grid_point_even :
    ∀ g (v : PauliLabel 2), (∑ i ∈ grids g, if v ∈ lines i then (1 : ZMod 2) else 0) = 0 := by
  decide

private theorem four_grids : ∀ i, ((univ : Finset (Fin 10)).filter (fun g => i ∈ grids g)).card = 4 := by
  decide

private theorem three_negative :
    ((univ : Finset (Fin 15)).filter (fun i => signList i = 1)).card = 3 := by decide

private lemma grid_sum (f : PauliLabel 2 → ZMod 2) (g : Fin 10) :
    ∑ i ∈ grids g, violationBit f (lines i) = 1 := by
  have hsplit (i : Fin 15) :
      ∑ v ∈ lines i, f v = ∑ v, if v ∈ lines i then f v else 0 := by
    rw [← sum_filter]
    simp
  have hzero : ∑ i ∈ grids g, ∑ v ∈ lines i, f v = 0 := by
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    apply sum_eq_zero
    intro v _
    have hfactor : (∑ i ∈ grids g, if v ∈ lines i then f v else 0) =
        (∑ i ∈ grids g, if v ∈ lines i then (1 : ZMod 2) else 0) * f v := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [hfactor, grid_point_even, zero_mul]
  simp only [violationBit, sign_correct, sum_add_distrib, hzero, grid_sign_odd, zero_add]

private lemma grid_has_violation (f : PauliLabel 2 → ZMod 2) (g : Fin 10) :
    ∃ i ∈ grids g, violationBit f (lines i) = 1 := by
  by_contra! h
  have hz : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
  have hsum : ∑ i ∈ grids g, violationBit f (lines i) = 0 :=
    sum_eq_zero fun i hi => hz _ (h i hi)
  rw [grid_sum] at hsum
  exact one_ne_zero hsum

private noncomputable def failures (f : PauliLabel 2 → ZMod 2) : Finset (Fin 15) :=
  univ.filter (fun i => violationBit f (lines i) = 1)

private lemma index_count (f : PauliLabel 2 → ZMod 2) :
    (failures f).card = (violatedContexts (isotropicLines 2) f).card := by
  have he : (failures f).image lines = violatedContexts (isotropicLines 2) f := by
    rw [violatedContexts, ← enumeration]
    ext l
    simp only [failures, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, hi, rfl⟩
  rw [← he, card_image_of_injective _ line_injective]

private lemma lower_bound (f : PauliLabel 2 → ZMod 2) :
    3 ≤ (violatedContexts (isotropicLines 2) f).card := by
  rw [← index_count]
  have hcover (g : Fin 10) : 1 ≤ ((failures f).filter fun i => i ∈ grids g).card := by
    obtain ⟨i, hi, hbad⟩ := grid_has_violation f g
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hbad⟩, hi⟩⟩
  have hcount : 10 ≤ (failures f).card * 4 := by
    calc
      10 = ∑ g : Fin 10, (1 : ℕ) := by simp
      _ ≤ ∑ g : Fin 10, ((failures f).filter fun i => i ∈ grids g).card :=
        sum_le_sum fun g _ => hcover g
      _ = ∑ i ∈ failures f, ((univ : Finset (Fin 10)).filter fun g => i ∈ grids g).card := by
        simp only [card_eq_sum_ones, sum_filter]
        exact sum_comm
      _ = (failures f).card * 4 := by simp [four_grids]
  omega

private lemma zero_count : (violatedContexts (isotropicLines 2) (fun _ => 0)).card = 3 := by
  rw [← index_count]
  simpa [failures, violationBit, sign_correct] using three_negative

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop contextualityDegree
  apply IsLeast.csInf_eq
  exact ⟨⟨fun _ => 0, zero_count⟩, fun n ⟨f, hf⟩ => hf ▸ lower_bound f⟩
