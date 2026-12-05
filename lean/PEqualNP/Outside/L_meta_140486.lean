import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140486_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [8, 7]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140486_aux

theorem PEqualNP.Outside.L_meta_140486 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574392332281184256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140486_aux.witness, PEqualNP.Outside.L_meta_140486_aux.basis, by decide, ?_⟩
  decide +kernel
