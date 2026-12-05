import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151214_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151214_aux

theorem PEqualNP.Outside.L_meta_151214 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14754017507706701952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_151214_aux.witness, PEqualNP.Outside.L_meta_151214_aux.basis, by decide, ?_⟩
  decide +kernel
