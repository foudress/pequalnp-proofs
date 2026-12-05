import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151542_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [10, 2]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151542_aux

theorem PEqualNP.Outside.L_meta_151542 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043209519168248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_151542_aux.witness, PEqualNP.Outside.L_meta_151542_aux.basis, by decide, ?_⟩
  decide +kernel
