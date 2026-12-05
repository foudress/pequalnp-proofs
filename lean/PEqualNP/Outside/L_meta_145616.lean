import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145616_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 5]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145616_aux

theorem PEqualNP.Outside.L_meta_145616 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073441165312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145616_aux.witness, PEqualNP.Outside.L_meta_145616_aux.basis, by decide, ?_⟩
  decide +kernel
