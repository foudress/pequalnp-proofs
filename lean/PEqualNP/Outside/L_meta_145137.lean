import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145137_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 1]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145137_aux

theorem PEqualNP.Outside.L_meta_145137 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17347865764631150592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145137_aux.witness, PEqualNP.Outside.L_meta_145137_aux.basis, by decide, ?_⟩
  decide +kernel
