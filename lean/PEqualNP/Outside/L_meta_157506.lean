import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157506_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157506_aux

theorem PEqualNP.Outside.L_meta_157506 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18080539541167078058 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_157506_aux.witness, PEqualNP.Outside.L_meta_157506_aux.basis, by decide, ?_⟩
  decide +kernel
