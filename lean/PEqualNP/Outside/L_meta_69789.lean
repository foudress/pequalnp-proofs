import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69789

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.and, [12, 4]⟩,
    ⟨GateOp.or, [13, 11]⟩,
    ⟨GateOp.or, [12, 10]⟩,
    ⟨GateOp.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_69789

open PEqualNP.Outside.L_meta_69789 in
theorem PEqualNP.Outside.L_meta_69789 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7475331 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
