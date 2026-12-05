import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170518_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [12, 6]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170518_aux

theorem PEqualNP.Outside.L_meta_170518 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (275955843136000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_170518_aux.witness, PEqualNP.Outside.L_meta_170518_aux.basis, by decide, ?_⟩
  decide +kernel
