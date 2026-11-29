import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70262

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [10, 2]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [11, 5]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [2, 14]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.or, [14, 12]⟩,
    ⟨GateOp.and, [15, 12]⟩,
    ⟨GateOp.or, [13, 18]⟩,
    ⟨GateOp.and, [17, 16]⟩,
    ⟨GateOp.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_70262

open PEqualNP.Outside.L_meta_70262 in
theorem PEqualNP.Outside.L_meta_70262 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12920039 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
