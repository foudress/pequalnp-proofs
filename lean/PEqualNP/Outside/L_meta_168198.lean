import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168198_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [11, 8]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168198_aux

theorem PEqualNP.Outside.L_meta_168198 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967953775971328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168198_aux.witness, PEqualNP.Outside.L_meta_168198_aux.basis, by decide, ?_⟩
  decide +kernel
