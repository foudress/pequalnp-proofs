import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147195_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147195_aux

theorem PEqualNP.Outside.L_meta_147195 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281471035506687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147195_aux.witness, PEqualNP.Outside.L_meta_147195_aux.basis, by decide, ?_⟩
  decide +kernel
