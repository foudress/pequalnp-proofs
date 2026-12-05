import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145369_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145369_aux

theorem PEqualNP.Outside.L_meta_145369 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557642818856681471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145369_aux.witness, PEqualNP.Outside.L_meta_145369_aux.basis, by decide, ?_⟩
  decide +kernel
