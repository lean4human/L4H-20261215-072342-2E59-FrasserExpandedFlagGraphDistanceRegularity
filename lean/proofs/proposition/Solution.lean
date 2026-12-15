import Target

universe u_1 u_2

def e2e59L : Fin 7 → Finset (Fin 7) :=
  ![{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}]

def e2e59I (p : ULift.{u_1} (Fin 7)) (b : ULift.{u_2} (Fin 7)) : Prop := p.down ∈ e2e59L b.down

instance e2e59I_dec (p : ULift.{u_1} (Fin 7)) (b : ULift.{u_2} (Fin 7)) :
    Decidable (e2e59I p b) := by
  unfold e2e59I; infer_instance

theorem e2e59_pairs_fin : ∀ p q : Fin 7, p ≠ q → ∃ b : Fin 7, (p ∈ e2e59L b ∧ q ∈ e2e59L b) ∧
    ∀ b' : Fin 7, p ∈ e2e59L b' ∧ q ∈ e2e59L b' → b' = b := by
  decide +kernel

theorem e2e59_pairs : ∀ ⦃p q : ULift.{u_1} (Fin 7)⦄, p ≠ q →
    ∃! b : ULift.{u_2} (Fin 7), e2e59I p b ∧ e2e59I q b := by
  intro p q hpq
  have hne : p.down ≠ q.down := fun h => hpq (by cases p; cases q; cases h; rfl)
  obtain ⟨b, hb, huniq⟩ := e2e59_pairs_fin p.down q.down hne
  refine ⟨ULift.up b, hb, fun b' hb' => ?_⟩
  have := huniq b'.down hb'
  cases b'
  cases this
  rfl

theorem e2e59_lines (b : ULift.{u_2} (Fin 7)) :
    Nat.card {p : ULift.{u_1} (Fin 7) // e2e59I p b} = 3 := by
  rw [Nat.card_congr (Equiv.subtypeEquiv Equiv.ulift (fun _ => Iff.rfl) :
    {p : ULift.{u_1} (Fin 7) // e2e59I p b} ≃ {x : Fin 7 // x ∈ e2e59L b.down})]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have h : ∀ c : Fin 7, (e2e59L c).card = 3 := by decide
  exact h b.down

theorem e2e59_ll {P : Type u_1} {B : Type u_2} {I : P → B → Prop} {K : ℕ} (x y : P × Fin K) :
    (frasserExpandedFlagGraph I K).Adj (Sum.inl x) (Sum.inl y) ↔ x.1 = y.1 ∧ x ≠ y := Iff.rfl

theorem e2e59_lr {P : Type u_1} {B : Type u_2} {I : P → B → Prop} {K : ℕ} (x : P × Fin K)
    (f : FrasserFlag I) :
    (frasserExpandedFlagGraph I K).Adj (Sum.inl x) (Sum.inr f) ↔ x.1 = f.val.1 := Iff.rfl

theorem e2e59_rl {P : Type u_1} {B : Type u_2} {I : P → B → Prop} {K : ℕ} (f : FrasserFlag I)
    (x : P × Fin K) :
    (frasserExpandedFlagGraph I K).Adj (Sum.inr f) (Sum.inl x) ↔ x.1 = f.val.1 := Iff.rfl

theorem e2e59_rr {P : Type u_1} {B : Type u_2} {I : P → B → Prop} {K : ℕ} (f g : FrasserFlag I) :
    (frasserExpandedFlagGraph I K).Adj (Sum.inr f : FrasserExpandedFlagVertex I K) (Sum.inr g) ↔
      f.val.2 = g.val.2 ∧ f ≠ g := Iff.rfl

theorem e2e59_key : ∀ d : Fin 7, d ∈ e2e59L 0 → d ≠ 0 → d ≠ 1 → d = 2 := by decide

theorem wishpool_disproof : ¬ wishpool_target_prop.{u_1, u_2} := by
  intro h
  have hcard : Nat.card (ULift.{u_1} (Fin 7)) = Nat.card (ULift.{u_2} (Fin 7)) := by
    rw [Nat.card_ulift, Nat.card_ulift]
  obtain ⟨-, f, hf⟩ := h (ULift.{u_1} (Fin 7)) (ULift.{u_2} (Fin 7)) e2e59I 1 3 hcard le_rfl
    e2e59_pairs e2e59_lines one_pos
  let F0 : FrasserFlag e2e59I.{u_1, u_2} := ⟨(ULift.up 0, ULift.up 0), by decide⟩
  let F1 : FrasserFlag e2e59I.{u_1, u_2} := ⟨(ULift.up 1, ULift.up 0), by decide⟩
  let F2 : FrasserFlag e2e59I.{u_1, u_2} := ⟨(ULift.up 2, ULift.up 0), by decide⟩
  let a : FrasserExpandedFlagVertex e2e59I.{u_1, u_2} 1 := Sum.inl (ULift.up 0, 0)
  have hF01 : F0 ≠ F1 := fun h => absurd (congrArg (fun g => g.val.1.down) h) (by decide)
  have hF02 : F0 ≠ F2 := fun h => absurd (congrArg (fun g => g.val.1.down) h) (by decide)
  have hF12 : F1 ≠ F2 := fun h => absurd (congrArg (fun g => g.val.1.down) h) (by decide)
  have haF0 : (frasserExpandedFlagGraph e2e59I.{u_1, u_2} 1).dist a (Sum.inr F0) = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr ((e2e59_lr _ _).mpr rfl)
  have hF0F1 : (frasserExpandedFlagGraph e2e59I.{u_1, u_2} 1).dist (Sum.inr F0) (Sum.inr F1) = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr ((e2e59_rr _ _).mpr ⟨rfl, hF01⟩)
  have h0 : Nat.card {z // (frasserExpandedFlagGraph e2e59I.{u_1, u_2} 1).dist a z = 1 ∧
      (frasserExpandedFlagGraph e2e59I.{u_1, u_2} 1).dist (Sum.inr F0) z = 1} = 0 := by
    rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨z, hz1, hz2⟩
    rw [SimpleGraph.dist_eq_one_iff_adj] at hz1 hz2
    rcases z with ⟨p, i⟩ | g
    · rw [e2e59_ll] at hz1
      exact hz1.2 (Prod.ext hz1.1 (Subsingleton.elim _ _))
    · rw [e2e59_lr] at hz1
      rw [e2e59_rr] at hz2
      exact hz2.2 (Subtype.ext (Prod.ext hz1 hz2.1))
  have h1 : Nat.card {z // (frasserExpandedFlagGraph e2e59I.{u_1, u_2} 1).dist (Sum.inr F0) z = 1 ∧
      (frasserExpandedFlagGraph e2e59I.{u_1, u_2} 1).dist (Sum.inr F1) z = 1} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨Sum.inr F2, SimpleGraph.dist_eq_one_iff_adj.mpr ((e2e59_rr _ _).mpr ⟨rfl, hF02⟩),
      SimpleGraph.dist_eq_one_iff_adj.mpr ((e2e59_rr _ _).mpr ⟨rfl, hF12⟩)⟩, ?_⟩
    rintro ⟨z, hz1, hz2⟩
    rw [SimpleGraph.dist_eq_one_iff_adj] at hz1 hz2
    rcases z with ⟨p, i⟩ | g
    · rw [e2e59_rl] at hz1 hz2
      exact absurd (congrArg ULift.down (hz1.symm.trans hz2)) (by decide)
    · rw [e2e59_rr] at hz1 hz2
      obtain ⟨⟨⟨d⟩, gb⟩, hg⟩ := g
      obtain ⟨hb, hne0⟩ := hz1
      obtain ⟨-, hne1⟩ := hz2
      change ULift.up 0 = gb at hb
      subst hb
      have hd : d ∈ e2e59L 0 := hg
      have hd0 : d ≠ 0 := by
        rintro rfl
        exact hne0 rfl
      have hd1 : d ≠ 1 := by
        rintro rfl
        exact hne1 rfl
      have hd2 := e2e59_key d hd hd0 hd1
      subst hd2
      rfl
  have e1 := hf a (Sum.inr F0) 1 1
  have e2 := hf (Sum.inr F0) (Sum.inr F1) 1 1
  rw [haF0, h0] at e1
  rw [hF0F1, h1] at e2
  omega
