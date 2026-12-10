-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.FiniteGroups.Quandles.GenevoisQ94Settlement

private abbrev toTargetAction {I : Type} [PartialOrder I] {G : I → Type}
    [∀ i, Group (G i)] {k : I} (A : D5.S3.FiniteGroups.Quandles.GenevoisQ94Settlement.LowerAction G k) :
    GenevoisQ94.LowerAction G k where
  onIndex := A.onIndex
  onFactor := A.onFactor
  one_action := A.one_action
  mul_action := A.mul_action

private abbrev toTargetSystem {I : Type} [PartialOrder I] {G : I → Type}
    [∀ i, Group (G i)] (S : D5.S3.FiniteGroups.Quandles.GenevoisQ94Settlement.QuandleSystem I G) :
    GenevoisQ94.QuandleSystem I G where
  oposet :=
    { orthogonal := S.oposet.orthogonal
      symmetric := S.oposet.symmetric
      irreflexive := S.oposet.irreflexive
      incomparable := S.oposet.incomparable
      downward := S.oposet.downward }
  nontrivial := S.nontrivial
  action k := toTargetAction (S.action k)
  preservesOrder := S.preservesOrder
  preservesOrthogonal := S.preservesOrthogonal
  quandle := S.quandle

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro affirmative
  refine D5.S3.FiniteGroups.Quandles.GenevoisQ94Settlement.result ?_
  intro I order G groups S J L g h
  exact affirmative I order G groups (@toTargetSystem I order G groups S) J L g h
