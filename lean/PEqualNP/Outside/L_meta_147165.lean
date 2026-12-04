import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147165_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147165_aux

theorem PEqualNP.Outside.L_meta_147165 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321755044687904768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147165_aux.witness, PEqualNP.Outside.L_meta_147165_aux.basis, by decide, ?_⟩
  decide +kernel
