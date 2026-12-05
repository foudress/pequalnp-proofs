import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160458_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [8, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160458_aux

theorem PEqualNP.Outside.L_meta_160458 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463698244446890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_160458_aux.witness, PEqualNP.Outside.L_meta_160458_aux.basis, by decide, ?_⟩
  decide +kernel
