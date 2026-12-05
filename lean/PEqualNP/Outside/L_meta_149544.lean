import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149544_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149544_aux

theorem PEqualNP.Outside.L_meta_149544 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463698227626239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_149544_aux.witness, PEqualNP.Outside.L_meta_149544_aux.basis, by decide, ?_⟩
  decide +kernel
