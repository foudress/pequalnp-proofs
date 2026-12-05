import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140103_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140103_aux

theorem PEqualNP.Outside.L_meta_140103 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17204013084956426240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_140103_aux.witness, PEqualNP.Outside.L_meta_140103_aux.basis, by decide, ?_⟩
  decide +kernel
