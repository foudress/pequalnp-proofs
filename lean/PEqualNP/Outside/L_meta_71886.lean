import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71886

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [10, 4]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.and, [12, 11]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [15, 11]⟩,
    ⟨GateOp.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_71886

open PEqualNP.Outside.L_meta_71886 in
theorem PEqualNP.Outside.L_meta_71886 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559277 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
