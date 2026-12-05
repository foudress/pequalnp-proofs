import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143961_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143961_aux

theorem PEqualNP.Outside.L_meta_143961 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374138987288595982 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143961_aux.witness, PEqualNP.Outside.L_meta_143961_aux.basis, by decide, ?_⟩
  decide +kernel
