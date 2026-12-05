import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151851_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.and, [6, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151851_aux

theorem PEqualNP.Outside.L_meta_151851 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459563531442462720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_151851_aux.witness, PEqualNP.Outside.L_meta_151851_aux.basis, by decide, ?_⟩
  decide +kernel
