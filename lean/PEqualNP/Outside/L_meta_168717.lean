import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168717_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [9, 1]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168717_aux

theorem PEqualNP.Outside.L_meta_168717 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738254084373479424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_168717_aux.witness, PEqualNP.Outside.L_meta_168717_aux.basis, by decide, ?_⟩
  decide +kernel
