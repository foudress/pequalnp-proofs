import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151682_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151682_aux

theorem PEqualNP.Outside.L_meta_151682 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085226220796215167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151682_aux.witness, PEqualNP.Outside.L_meta_151682_aux.basis, by decide, ?_⟩
  decide +kernel
