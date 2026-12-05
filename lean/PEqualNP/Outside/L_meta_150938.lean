import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150938_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150938_aux

theorem PEqualNP.Outside.L_meta_150938 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (252645130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150938_aux.witness, PEqualNP.Outside.L_meta_150938_aux.basis, by decide, ?_⟩
  decide +kernel
