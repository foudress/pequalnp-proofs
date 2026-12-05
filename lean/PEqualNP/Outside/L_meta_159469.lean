import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159469_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159469_aux

theorem PEqualNP.Outside.L_meta_159469 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18370463191084826623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159469_aux.witness, PEqualNP.Outside.L_meta_159469_aux.basis, by decide, ?_⟩
  decide +kernel
