import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171358_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 0]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171358_aux

theorem PEqualNP.Outside.L_meta_171358 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062530730494263295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_171358_aux.witness, PEqualNP.Outside.L_meta_171358_aux.basis, by decide, ?_⟩
  decide +kernel
