import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149497_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149497_aux

theorem PEqualNP.Outside.L_meta_149497 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592571148800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_149497_aux.witness, PEqualNP.Outside.L_meta_149497_aux.basis, by decide, ?_⟩
  decide +kernel
