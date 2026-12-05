import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144541_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [1, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144541_aux

theorem PEqualNP.Outside.L_meta_144541 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14901512646637186764 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144541_aux.witness, PEqualNP.Outside.L_meta_144541_aux.basis, by decide, ?_⟩
  decide +kernel
