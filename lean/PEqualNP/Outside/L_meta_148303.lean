import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148303_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [7, 7]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148303_aux

theorem PEqualNP.Outside.L_meta_148303 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709341900 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148303_aux.witness, PEqualNP.Outside.L_meta_148303_aux.basis, by decide, ?_⟩
  decide +kernel
