import Mathlib

-- Adapted from TrureTuring, D5/S3/FiniteGroups/Quandles/GenevoisQ94Settlement.lean
-- at 60e05b8f00446405fcf3d4251896a4c004852ef7, lines 30–112.

structure GenevoisQ94.Oposet (I : Type) [PartialOrder I] where
  orthogonal : I → I → Prop
  symmetric : Std.Symm orthogonal
  irreflexive : ∀ i : I, ¬ orthogonal i i
  incomparable : ∀ {i j : I}, orthogonal i j → ¬ i ≤ j ∧ ¬ j ≤ i
  downward : ∀ {i j k : I}, i ≤ j → orthogonal j k → orthogonal i k

abbrev GenevoisQ94.LowerIndex {I : Type} [PartialOrder I] (k : I) := {i : I // i < k}

structure GenevoisQ94.LowerAction {I : Type} [PartialOrder I] (G : I → Type)
    [∀ i, Group (G i)] (k : I) where
  onIndex : G k →* Equiv.Perm (GenevoisQ94.LowerIndex k)
  onFactor : ∀ (b : G k) (i : GenevoisQ94.LowerIndex k), G i.val ≃* G (onIndex b i).val
  one_action : ∀ (i : GenevoisQ94.LowerIndex k) (a : G i.val),
    (⟨onIndex 1 i, onFactor 1 i a⟩ : Σ j : GenevoisQ94.LowerIndex k, G j.val) = ⟨i, a⟩
  mul_action : ∀ (b c : G k) (i : GenevoisQ94.LowerIndex k) (a : G i.val),
    (⟨onIndex (b * c) i, onFactor (b * c) i a⟩ : Σ j : GenevoisQ94.LowerIndex k, G j.val) =
      ⟨onIndex b (onIndex c i), onFactor b (onIndex c i) (onFactor c i a)⟩

def GenevoisQ94.LowerAction.apply {I : Type} [PartialOrder I] {G : I → Type}
    [∀ i, Group (G i)] {k : I} (A : GenevoisQ94.LowerAction G k) (b : G k) (i : GenevoisQ94.LowerIndex k)
    (a : G i.val) : Σ j : GenevoisQ94.LowerIndex k, G j.val :=
  ⟨A.onIndex b i, A.onFactor b i a⟩

def GenevoisQ94.PreservesOrder {I : Type} [PartialOrder I] {G : I → Type}
    [∀ i, Group (G i)] {k : I} (A : GenevoisQ94.LowerAction G k) : Prop :=
  ∀ (b : G k) (i j : GenevoisQ94.LowerIndex k), A.onIndex b i ≤ A.onIndex b j ↔ i ≤ j

def GenevoisQ94.IsQuandleAction {I : Type} [PartialOrder I] {G : I → Type}
    [∀ i, Group (G i)] (A : ∀ k : I, GenevoisQ94.LowerAction G k)
    (order : ∀ k : I, GenevoisQ94.PreservesOrder (A k)) : Prop :=
  ∀ (i j k : I) (hij : i < j) (hjk : j < k)
      (a : G i) (b : G j) (c : G k),
    let aUnderB := (A j).apply b ⟨i, hij⟩ a
    let aUnderC := (A k).apply c ⟨i, lt_trans hij hjk⟩ a
    let bUnderC := (A k).apply c ⟨j, hjk⟩ b
    let aLeft := (A k).apply c ⟨aUnderB.1.val, lt_trans aUnderB.1.property hjk⟩ aUnderB.2
    let hij' : aUnderC.1.val < bUnderC.1.val :=
      (lt_iff_lt_of_le_iff_le' (order k c _ _) (order k c _ _)).2 hij
    let aRight := (A bUnderC.1.val).apply bUnderC.2 ⟨aUnderC.1.val, hij'⟩ aUnderC.2
    (⟨aLeft.1.val, aLeft.2⟩ : Σ l : I, G l) = ⟨aRight.1.val, aRight.2⟩

structure GenevoisQ94.QuandleSystem (I : Type) [PartialOrder I] (G : I → Type)
    [∀ i, Group (G i)] where
  oposet : GenevoisQ94.Oposet I
  nontrivial : ∀ i : I, Nontrivial (G i)
  action : ∀ k : I, GenevoisQ94.LowerAction G k
  preservesOrder : ∀ k : I, GenevoisQ94.PreservesOrder (action k)
  preservesOrthogonal : ∀ (k : I) (b : G k) (i j : GenevoisQ94.LowerIndex k),
    oposet.orthogonal ((action k).onIndex b i).val ((action k).onIndex b j).val ↔
      oposet.orthogonal i.val j.val
  quandle : GenevoisQ94.IsQuandleAction action preservesOrder

def GenevoisQ94.relators {I : Type} [PartialOrder I] {G : I → Type}
    [∀ i, Group (G i)] (S : GenevoisQ94.QuandleSystem I G) : Set (Monoid.CoprodI G) :=
  {r | ∃ (i j : I) (a : G i) (b : G j),
    let ai := Monoid.CoprodI.of a
    let bj := Monoid.CoprodI.of b
    (S.oposet.orthogonal i j ∧ r = ai * bj * (bj * ai)⁻¹) ∨
      ∃ h : i < j,
        let ba := (S.action j).apply b ⟨i, h⟩ a
        r = ai * bj * (bj * Monoid.CoprodI.of ba.2)⁻¹}

abbrev GenevoisQ94.QuandleProduct {I : Type} [PartialOrder I] {G : I → Type}
    [∀ i, Group (G i)] (S : GenevoisQ94.QuandleSystem I G) :=
  Monoid.CoprodI G ⧸ Subgroup.normalClosure (GenevoisQ94.relators S)

def GenevoisQ94.factor {I : Type} [PartialOrder I] {G : I → Type}
    [∀ i, Group (G i)] (S : GenevoisQ94.QuandleSystem I G) (i : I) : G i →* GenevoisQ94.QuandleProduct S :=
  (QuotientGroup.mk' (Subgroup.normalClosure (GenevoisQ94.relators S))).comp Monoid.CoprodI.of

def GenevoisQ94.standardParabolic {I : Type} [PartialOrder I] {G : I → Type}
    [∀ i, Group (G i)] (S : GenevoisQ94.QuandleSystem I G) (J : Set I) :
    Subgroup (GenevoisQ94.QuandleProduct S) :=
  Subgroup.closure {q | ∃ (j : I), j ∈ J ∧ ∃ a : G j, GenevoisQ94.factor S j a = q}

def wishpool_target_prop : Prop :=
  ∀ (I : Type) (_ : PartialOrder I) (G : I → Type) (_ : ∀ i : I, Group (G i))
    (S : GenevoisQ94.QuandleSystem I G) (J L : Set I) (g h : GenevoisQ94.QuandleProduct S),
    ∃ (T : Set I) (k : GenevoisQ94.QuandleProduct S),
      (GenevoisQ94.standardParabolic S J).map (MulAut.conj g).toMonoidHom ⊓
        (GenevoisQ94.standardParabolic S L).map (MulAut.conj h).toMonoidHom =
          (GenevoisQ94.standardParabolic S T).map (MulAut.conj k).toMonoidHom
