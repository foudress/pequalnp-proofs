import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156512_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156512_aux

theorem PEqualNP.Outside.L_meta_156512 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650246712992290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_156512_aux.witness, PEqualNP.Outside.L_meta_156512_aux.basis, by decide, ?_⟩
  decide +kernel
