import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151070_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [2, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151070_aux

theorem PEqualNP.Outside.L_meta_151070 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11538222245862178816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151070_aux.witness, PEqualNP.Outside.L_meta_151070_aux.basis, by decide, ?_⟩
  decide +kernel
