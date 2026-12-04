import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146347_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146347_aux

theorem PEqualNP.Outside.L_meta_146347 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18161891401507012608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146347_aux.witness, PEqualNP.Outside.L_meta_146347_aux.basis, by decide, ?_⟩
  decide +kernel
