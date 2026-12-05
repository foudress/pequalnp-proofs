import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141961_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141961_aux

theorem PEqualNP.Outside.L_meta_141961 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650249289959560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141961_aux.witness, PEqualNP.Outside.L_meta_141961_aux.basis, by decide, ?_⟩
  decide +kernel
