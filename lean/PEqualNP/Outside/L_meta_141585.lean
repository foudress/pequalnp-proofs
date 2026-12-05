import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141585_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141585_aux

theorem PEqualNP.Outside.L_meta_141585 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433233068669009919 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141585_aux.witness, PEqualNP.Outside.L_meta_141585_aux.basis, by decide, ?_⟩
  decide +kernel
