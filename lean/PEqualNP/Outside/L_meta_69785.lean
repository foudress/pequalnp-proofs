import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69785

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.and, [12, 10]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.and, [15, 13]⟩], 16⟩

end PEqualNP.Outside.L_meta_69785

open PEqualNP.Outside.L_meta_69785 in
theorem PEqualNP.Outside.L_meta_69785 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7474275 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
