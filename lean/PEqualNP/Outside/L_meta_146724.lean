import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146724_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [9, 6]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146724_aux

theorem PEqualNP.Outside.L_meta_146724 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085366475361816335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146724_aux.witness, PEqualNP.Outside.L_meta_146724_aux.basis, by decide, ?_⟩
  decide +kernel
