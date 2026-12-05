import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165732_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.and, [12, 8]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165732_aux

theorem PEqualNP.Outside.L_meta_165732 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650249896307370 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_165732_aux.witness, PEqualNP.Outside.L_meta_165732_aux.basis, by decide, ?_⟩
  decide +kernel
