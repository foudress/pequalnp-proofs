import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166923_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166923_aux

theorem PEqualNP.Outside.L_meta_166923 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072854293765 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_166923_aux.witness, PEqualNP.Outside.L_meta_166923_aux.basis, by decide, ?_⟩
  decide +kernel
