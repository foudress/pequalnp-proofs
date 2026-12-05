import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169230_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169230_aux

theorem PEqualNP.Outside.L_meta_169230 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (864704322796260356 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_169230_aux.witness, PEqualNP.Outside.L_meta_169230_aux.basis, by decide, ?_⟩
  decide +kernel
