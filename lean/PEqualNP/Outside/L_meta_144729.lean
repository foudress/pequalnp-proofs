import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144729_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [8, 2]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144729_aux

theorem PEqualNP.Outside.L_meta_144729 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294086451893432320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144729_aux.witness, PEqualNP.Outside.L_meta_144729_aux.basis, by decide, ?_⟩
  decide +kernel
