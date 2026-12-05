import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169372_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [12, 11]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169372_aux

theorem PEqualNP.Outside.L_meta_169372 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374950366743884595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_169372_aux.witness, PEqualNP.Outside.L_meta_169372_aux.basis, by decide, ?_⟩
  decide +kernel
