import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141481_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [4, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141481_aux

theorem PEqualNP.Outside.L_meta_141481 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463698244403215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_141481_aux.witness, PEqualNP.Outside.L_meta_141481_aux.basis, by decide, ?_⟩
  decide +kernel
